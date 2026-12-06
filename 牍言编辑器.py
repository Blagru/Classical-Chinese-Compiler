# -*- coding: utf-8 -*-
"""牍言：文言汇编语言之编辑器与编译器（Python + tkinter，需 Python 3.8 以上）"""
import json
import math
import os
import random
import re
import sys
import time
import tkinter as tk
from tkinter import filedialog, messagebox
from tkinter import font as tkfont
from tkinter import ttk

# ==================== 编译器 ====================
REGS = '甲乙丙丁戊己庚辛'
MEM_SIZE, STACK_MAX = 4096, 1000
SAFE = 2 ** 53 - 1          # 数之上限（与网页版一致）

# w=可写 v=值 l=标目 p=值或文；末尾 + 表示可续
OPS = {
    '令': 'wv', '易': 'ww', '加': 'wv', '减': 'wv', '乘': 'wv', '除': 'wv', '余': 'wv', '幂': 'wv', '根': 'w',
    '增': 'w', '损': 'w', '反': 'w', '绝': 'w', '取大': 'wv', '取小': 'wv',
    '与': 'wv', '或': 'wv', '异': 'wv', '非': 'w', '左移': 'wv', '右移': 'wv',
    '较': 'vv', '跃': 'l', '等跃': 'l', '异跃': 'l', '大跃': 'l', '小跃': 'l', '不大跃': 'l', '不小跃': 'l', '循': 'wl',
    '压': 'v', '弹': 'w', '备': '', '复': '', '召': 'l', '归': '',
    '抄': 'vvv', '填': 'vvv', '量': 'wv', '校': 'vv', '析': 'wv', '化': 'vv',
    '书': 'p+', '吟': 'v', '字': 'v', '诵': 'v', '行': '', '清': '', '问': 'w', '读': 'w', '阅': 'vv',
    '卜': 'wvv', '历': 'wv', '候': 'v', '毕': '',
}
QUOTES = {'「': '」', '『': '』', '“': '”', '‘': '’'}
BRACKETS = {'【': '】', '（': '）'}
PAIRS = {**QUOTES, **BRACKETS}
# 运算式之符与其先后（数大者先）
PRIORITY = {'幂': 6, '乘': 5, '除': 5, '余': 5, '加': 4, '减': 4, '左移': 3, '右移': 3, '与': 2, '异': 1, '或': 0}
OLD_SIGNS = {'＋': '加', '－': '减'}
NUM_RE = re.compile('负?(?:[零〇一二两三四五六七八九十百千万亿]+|[０-９]+)')
STR_RE = re.compile(r'^(?:「(.*)」|“(.*)”)$')
CHR_RE = re.compile(r'^(?:『(.)』|‘(.)’)$')
DIGIT = {'零': 0, '〇': 0, '一': 1, '二': 2, '两': 2, '三': 3, '四': 4, '五': 5, '六': 6, '七': 7, '八': 8, '九': 9}
UNIT = {'十': 10, '百': 100, '千': 1000}


def str_of(t):
    m = STR_RE.match(t)
    return None if not m else (m.group(1) if m.group(1) is not None else m.group(2))


def parse_num(s):
    sign = 1
    if s.startswith('负'):
        sign, s = -1, s[1:]
    if not s or len(s) > 100:
        return None
    if re.fullmatch('[０-９]+', s):
        return sign * int(''.join(str(ord(c) - 0xFF10) for c in s))
    if not re.fullmatch('[零〇一二两三四五六七八九十百千万亿]+', s):
        return None
    if not re.search('[十百千万亿]', s):
        return sign * int(''.join(str(DIGIT[c]) for c in s))
    total = section = num = 0
    for c in s:
        if c in DIGIT:
            num = DIGIT[c]
        elif c in UNIT:
            section += (num or 1) * UNIT[c]
            num = 0
        elif c == '万':
            total += (section + num) * 10 ** 4
            section = num = 0
        else:
            total = (total + section + num) * 10 ** 8
            section = num = 0
    return sign * (total + section + num)


def to_han(n):
    if n < 0:
        return '负' + to_han(-n)
    digits = '零一二三四五六七八九'

    def g(x):
        for u, name, floor in ((10 ** 8, '亿', 10 ** 7), (10 ** 4, '万', 10 ** 3)):
            if x >= u:
                hi, lo = divmod(x, u)
                tail = ('零' if lo < floor else '') + g(lo) if lo else ''
                return g(hi) + name + tail
        s, zero = '', False
        for u, name in ((1000, '千'), (100, '百'), (10, '十'), (1, '')):
            d = x // u % 10
            if d:
                s += ('零' if zero else '') + digits[d] + name
                zero = False
            elif s:
                zero = True
        return s or '零'

    return re.sub('^一十', '十', g(n))


def read_num(t):
    t = re.sub('^[-－]', '负', t.strip())
    t = re.sub('[0-9]', lambda m: chr(0xFF10 + int(m.group())), t)
    return parse_num(t)


def split_args(s):
    """按分隔符切分；引号与括号自成一段，与汉字相邻无须空格"""
    out, cur, stack = [], '', []

    def cut():
        nonlocal cur
        if cur.strip():
            out.append(cur.strip())
        cur = ''

    for ch in s:
        if stack:
            cur += ch
            if ch == stack[-1]:
                stack.pop()
                if not stack:
                    cut()
            elif stack[-1] in BRACKETS.values() and ch in PAIRS:
                stack.append(PAIRS[ch])
        elif ch in PAIRS:
            cut()
            stack.append(PAIRS[ch])
            cur = ch
        elif ch in '，、' or ch.isspace():
            cut()
        else:
            cur += ch
    cut()
    return out


def strip_comment(s):
    close = None
    for i, ch in enumerate(s):
        if close:
            if ch == close:
                close = None
        elif ch in QUOTES:
            close = QUOTES[ch]
        elif ch == '※':
            return s[:i]
    return s


class ExprError(Exception):
    pass


def tokenize(s, names):
    out, p = [], 0
    while p < len(s):
        ch = s[p]
        if ch.isspace():
            p += 1
            continue
        if ch in '（）【】':
            out.append((ch, None))
            p += 1
            continue
        c = re.match('『(.)』|‘(.)’', s[p:])
        if c:
            out.append(('v', {'t': 'n', 'v': ord(c.group(1) or c.group(2))}))
            p += len(c.group())
            continue
        name = max((n for n in names if s.startswith(n, p)), key=len, default='')
        sign = next((o for o in list(PRIORITY) + list(OLD_SIGNS) if s.startswith(o, p)), '')
        number = NUM_RE.match(s, p)
        if name and len(name) >= len(sign):
            out.append(('v', {'t': 'n', 'v': names[name]}))
            p += len(name)
        elif sign:
            out.append(('o', OLD_SIGNS.get(sign, sign)))
            p += len(sign)
        elif number and parse_num(number.group()) is not None:
            out.append(('v', {'t': 'n', 'v': parse_num(number.group())}))
            p = number.end()
        elif ch in REGS:
            out.append(('v', {'t': 'r', 'v': REGS.index(ch)}))
            p += 1
        else:
            raise ExprError(f'式中有不识之字：{ch}')
    if len(out) > 80:
        raise ExprError('运算式过长')
    return out


def parse_expr(text, names):
    """解析「【…】」或「（…）」为运算树"""
    tokens, pos = tokenize(text, names), 0

    def peek():
        return tokens[pos] if pos < len(tokens) else (None, None)

    def take(kind):
        nonlocal pos
        if peek()[0] != kind:
            raise ExprError('运算式不全，或括号不偶')
        pos += 1
        return tokens[pos - 1][1]

    def primary():
        kind = peek()[0]
        if kind == 'v':
            return take('v')
        if kind == '（':
            take('（')
            node = binary(0)
            take('）')
            return node
        take('【')
        node = binary(0)
        take('】')
        return {'t': 'm', 'a': node}

    def binary(floor):
        nonlocal pos
        left = primary()
        while peek()[0] == 'o' and PRIORITY[peek()[1]] >= floor:
            op = take('o')
            right = binary(PRIORITY[op] + (0 if op == '幂' else 1))
            left = {'t': 'e', 'op': op, 'l': left, 'r': right}
        return left

    node = primary()
    if pos != len(tokens):
        raise ExprError('运算式有余赘')
    return node


def const_value(node):
    """纯常数之式可于勘校时算定；否则返回 None"""
    if node['t'] == 'n':
        return node['v']
    if node['t'] != 'e':
        return None
    x, y = const_value(node['l']), const_value(node['r'])
    if x is None or y is None:
        return None
    try:
        return MATH[node['op']](x, y)
    except VMError as e:
        raise ExprError(str(e))


def compile_source(src):
    errors, code, data, labels, names, pending = [], [], [], {}, {}, []

    def err(line, msg):
        errors.append({'line': line, 'msg': msg})

    def bad_name(n):
        return ((len(n) == 1 and n in REGS) or parse_num(n) is not None
                or re.search(r'[，、。：「」『』“”‘’【】（）＋－※\s!-~]', n) is not None)

    def declare(line, op, args):
        name, vals = (args[0] if args else ''), args[1:]
        if not name or not vals or (op == '定' and len(vals) != 1):
            return err(line, f'「{op}」须具名与值，如：{op}　某，五')
        if bad_name(name):
            return err(line, f'「{name}」不可为名')
        if name in names or name in labels:
            return err(line, f'「{name}」之名重出')
        if op == '定':
            ch = CHR_RE.match(vals[0])
            n = ord(ch.group(1) or ch.group(2)) if ch else parse_num(vals[0])
            if n is None and vals[0].startswith('（'):
                try:
                    n = const_value(parse_expr(vals[0], names))
                except ExprError as e:
                    return err(line, str(e))
            if n is None:
                return err(line, f'其值不可识：{vals[0]}')
            names[name] = n
            return
        names[name] = len(data)
        for v in vals:
            text = str_of(v)
            if text is not None:
                data.extend(ord(c) for c in text)
                data.append(0)
            elif re.match('^空.+', v):
                n = parse_num(v[1:])
                if n is None or n < 0 or n > MEM_SIZE:
                    return err(line, f'虚位之数有误：{v}')
                data.extend([0] * n)
            else:
                n = parse_num(v)
                if n is None or abs(n) > SAFE:
                    return err(line, f'所藏之值不可识：{v}')
                data.append(n)
            if len(data) > MEM_SIZE:
                return err(line, '所藏逾府库之量')

    # 第一遍：标目、数据、指令
    for line, raw in enumerate(re.split(r'\r?\n', src), 1):
        s = strip_comment(raw).strip()
        m = re.match(r'^([^：「『“‘【（\s，]+)：(.*)$', s)
        if m:
            n = m.group(1)
            if bad_name(n):
                err(line, f'「{n}」不可为标目')
            elif n in labels or n in names:
                err(line, f'「{n}」之名重出')
            else:
                labels[n] = len(code)
            s = m.group(2).strip()
        s = re.sub('。$', '', s).strip()
        if not s:
            continue
        head = re.match(r'^([^\s，「『“‘【（]*)[\s，]*(.*)$', s)
        op, args = (head.group(1), split_args(head.group(2))) if head else (s, [])
        if op in ('藏', '定'):
            declare(line, op, args)
            continue
        if op not in OPS:
            if re.search('[!-~]', s):
                err(line, f'杂有半角符号，请施「化为全角」。未识之令：{op}')
            else:
                err(line, f'未识之令：{op or s}（令与汉字之间，须隔以空）')
            continue
        sig = OPS[op]
        more = sig.endswith('+')
        if more:
            sig = sig[0]
        if (not args) if more else (len(args) != len(sig)):
            want = '至少一' if more else to_han(len(sig))
            err(line, f'「{op}」当携{want}事，今得{to_han(len(args))}')
            continue
        ins = {'op': op, 'args': [None] * len(args), 'line': line}
        for k, a in enumerate(args):
            pending.append((ins, k, a, sig if more else sig[k], line))
        code.append(ins)

    # 第二遍：解析操作数
    def value(t):
        if len(t) == 1 and t in REGS:
            return {'t': 'r', 'v': REGS.index(t)}
        n = parse_num(t)
        if n is not None:
            return {'t': 'n', 'v': n}
        if t in names:
            return {'t': 'n', 'v': names[t]}
        c = CHR_RE.match(t)
        return {'t': 'n', 'v': ord(c.group(1) or c.group(2))} if c else None

    for ins, k, a, kind, line in pending:
        r = None
        if kind == 'l':
            if a not in labels:
                err(line, f'无此标目：{a}')
                continue
            r = {'t': 'l', 'v': labels[a]}
        elif a[:1] in BRACKETS:
            try:
                r = parse_expr(a, names)
            except ExprError as e:
                err(line, f'{a}：{e}')
                continue
            if kind == 'w' and r['t'] not in 'rm':
                err(line, f'「{a}」不可书入，惟八干与【库址】可')
                continue
        elif kind == 'p' and str_of(a) is not None:
            r = {'t': 's', 'v': str_of(a)}
        else:
            r = value(a)
            if kind == 'w' and r and r['t'] != 'r':
                err(line, f'「{a}」不可书入，惟八干与【库址】可')
                continue
        if not r:
            err(line, f'此事不可解：{a}')
            continue
        ins['args'][k] = r

    errors.sort(key=lambda e: e['line'])
    return {'code': code, 'data': data, 'errors': errors}


def load_binary(text):
    """读 .简 文件并验其体例（与网页版之 .简 通用）"""
    p = json.loads(text)
    assert p['magic'] == '牍言'
    code, data = p['code'], p['data']

    def num(v):
        return type(v) is int and abs(v) <= SAFE

    def ok(a, kind, depth=0):
        t = a['t']
        if depth > 80:
            return False
        if kind == 'l':
            return t == 'l' and num(a['v']) and 0 <= a['v'] <= len(code)
        if t == 'r':
            return num(a['v']) and 0 <= a['v'] < 8
        if t == 'm':
            if 'a' in a:
                return ok(a['a'], 'v', depth + 1)
            return a['s'] in (1, -1) and all(x['t'] in 'rn' and ok(x, 'v') for x in (a['b'], a['o']))
        if kind == 'w':
            return False
        if t == 'e':
            return a['op'] in PRIORITY and ok(a['l'], 'v', depth + 1) and ok(a['r'], 'v', depth + 1)
        if t == 's':
            return kind == 'p' and isinstance(a['v'], str)
        return t == 'n' and num(a['v'])

    for c in code:
        sig, args = OPS[c['op']], c['args']
        kinds = sig[0] * len(args) if sig.endswith('+') else sig
        assert args or not sig.endswith('+')
        assert len(args) == len(kinds) and all(ok(a, k) for a, k in zip(args, kinds))
        assert num(c['line'])
    assert len(data) <= MEM_SIZE and all(num(v) for v in data)
    return {'code': code, 'data': data, 'errors': []}


def arg_text(a, nested=False):
    t = a['t']
    if t == 'r':
        return REGS[a['v']]
    if t == 'n':
        return to_han(a['v'])
    if t == 'l':
        return '→' + to_han(a['v'])
    if t == 's':
        return f"「{a['v']}」"
    if t == 'e':
        body = arg_text(a['l'], True) + a['op'] + arg_text(a['r'], True)
        return f'（{body}）' if nested else body
    if 'a' in a:
        return f"【{arg_text(a['a'])}】"
    off = ''                                   # 旧版 .简 之库址
    if a['o']['t'] == 'r' or a['o']['v']:
        off = ('减' if a['s'] < 0 else '加') + arg_text(a['o'])
    return f"【{arg_text(a['b'])}{off}】"


def listing(prog):
    rows = ['%s%s　%s' % (to_han(i).ljust(5, '　'), c['op'], '，'.join(arg_text(a) for a in c['args']))
            for i, c in enumerate(prog['code'])]
    return '\n'.join(rows) or '（无一令）'


# ==================== 虚拟机 ====================
class VMError(Exception):
    pass


def int32(x):
    x &= 0xFFFFFFFF
    return x - 0x100000000 if x & 0x80000000 else x


def trunc_div(x, y):
    if y == 0:
        raise VMError('不可以零为除数')
    q = abs(x) // abs(y)
    return q if (x < 0) == (y < 0) else -q


def power(x, y):
    if y < 0:
        raise VMError('幂次不可为负')
    if abs(x) > 1 and y > 60:
        raise VMError('其数过巨，不可载')
    return x ** (y if abs(x) > 1 else min(y, 2 - y % 2))


MATH = {
    '加': lambda x, y: x + y, '减': lambda x, y: x - y, '乘': lambda x, y: x * y,
    '除': trunc_div, '余': lambda x, y: x - y * trunc_div(x, y), '幂': power,
    '取大': max, '取小': min,
    '与': lambda x, y: int32(x & y), '或': lambda x, y: int32(x | y), '异': lambda x, y: int32(x ^ y),
    '左移': lambda x, y: int32(int32(x) << (y & 31)), '右移': lambda x, y: int32(x) >> (y & 31),
}
JUMPS = {
    '跃': lambda c: True, '等跃': lambda c: c == 0, '异跃': lambda c: c != 0, '大跃': lambda c: c > 0,
    '小跃': lambda c: c < 0, '不大跃': lambda c: c <= 0, '不小跃': lambda c: c >= 0,
}


class VM:
    """io 须具 write(s)、clear()、read_line()、read_char()（无输入时返回 None）"""

    def __init__(self, prog, io):
        self.code, self.io = prog['code'], io
        self.reg = [0] * 8
        self.mem = [0] * MEM_SIZE
        self.mem[:len(prog['data'])] = prog['data']
        self.stack, self.calls = [], []
        self.pc = self.cmp = self.steps = self.delay = 0
        self.done = not self.code

    def at(self, p):
        if not 0 <= p < MEM_SIZE:
            raise VMError(f'库址越界：{to_han(p)}')
        return p

    def addr(self, a):
        if 'a' in a:
            return self.at(self.get(a['a']))
        return self.at(self.get(a['b']) + a['s'] * self.get(a['o']))

    def get(self, a):
        if a['t'] == 'r':
            return self.reg[a['v']]
        if a['t'] == 'm':
            return self.mem[self.addr(a)]
        if a['t'] == 'e':
            value = MATH[a['op']](self.get(a['l']), self.get(a['r']))
            if abs(value) > SAFE:
                raise VMError('其数过巨，不可载')
            return value
        return a['v']

    def set(self, a, v):
        if abs(v) > SAFE:
            raise VMError('其数过巨，不可载')
        if a['t'] == 'r':
            self.reg[a['v']] = v
        else:
            self.mem[self.addr(a)] = v

    def chr(self, n):
        if not 0 <= n <= 0x10FFFF or 0xD800 <= n <= 0xDFFF:
            raise VMError(f'无此字码：{to_han(n)}')
        return chr(n)

    def span(self, p, n):
        if n < 0:
            raise VMError('其数不可为负')
        if n:
            self.at(p)
            self.at(p + n - 1)
        return p, p + n

    def text(self, p):
        out = []
        self.at(p)
        while self.mem[p]:
            out.append(self.chr(self.mem[p]))
            p = self.at(p + 1)
        return ''.join(out)

    def put(self, p, s):
        values = [ord(c) for c in s] + [0]
        start, end = self.span(p, len(values))
        self.mem[start:end] = values

    def push(self, v):
        if len(self.stack) >= STACK_MAX:
            raise VMError('叠已盈')
        self.stack.append(v)

    def step(self):
        """行一步；返回 'ok' | 'wait'(待答) | 'sleep'(暂候) | 'done'"""
        if self.done:
            return 'done'
        ins = self.code[self.pc]
        op, args = ins['op'], ins['args']
        a, b, d = (list(args) + [None] * 3)[:3]
        nxt, result = self.pc + 1, 'ok'
        get, put_to = self.get, self.set

        if op in MATH:
            put_to(a, MATH[op](get(a), get(b)))
        elif op in JUMPS:
            if JUMPS[op](self.cmp):
                nxt = a['v']
        elif op == '令':
            put_to(a, get(b))
        elif op == '易':
            x, y = get(a), get(b)
            put_to(a, y)
            put_to(b, x)
        elif op == '根':
            if get(a) < 0:
                raise VMError('负数不可开方')
            put_to(a, math.isqrt(get(a)))
        elif op == '增':
            put_to(a, get(a) + 1)
        elif op == '损':
            put_to(a, get(a) - 1)
        elif op == '反':
            put_to(a, -get(a))
        elif op == '绝':
            put_to(a, abs(get(a)))
        elif op == '非':
            put_to(a, int32(~get(a)))
        elif op == '较':
            x, y = get(a), get(b)
            self.cmp = (x > y) - (x < y)
        elif op == '循':
            x = get(a) - 1
            put_to(a, x)
            if x > 0:
                nxt = b['v']
        elif op == '压':
            self.push(get(a))
        elif op == '弹':
            if not self.stack:
                raise VMError('叠已空，无可取')
            put_to(a, self.stack.pop())
        elif op == '备':
            for v in list(self.reg):
                self.push(v)
        elif op == '复':
            if len(self.stack) < 8:
                raise VMError('叠中不足八数，无以复')
            self.reg, self.stack = self.stack[-8:], self.stack[:-8]
        elif op == '召':
            if len(self.calls) >= STACK_MAX:
                raise VMError('召之过深')
            self.calls.append(nxt)
            nxt = a['v']
        elif op == '归':
            if not self.calls:
                raise VMError('未召而归')
            nxt = self.calls.pop()
        elif op == '抄':
            n = get(d)
            to, _ = self.span(get(a), n)
            s, e = self.span(get(b), n)
            self.mem[to:to + n] = self.mem[s:e]
        elif op == '填':
            s, e = self.span(get(a), get(d))
            self.mem[s:e] = [get(b)] * (e - s)
        elif op == '量':
            put_to(a, len(self.text(get(b))))
        elif op == '校':
            x, y = self.text(get(a)), self.text(get(b))
            self.cmp = (x > y) - (x < y)
        elif op == '析':
            t = self.text(get(b))
            n = read_num(t)
            if n is None:
                raise VMError(f'此文非数：{t}')
            put_to(a, n)
        elif op == '化':
            self.put(get(a), to_han(get(b)))
        elif op == '书':
            for x in args:
                self.io.write(x['v'] if x['t'] == 's' else to_han(get(x)))
        elif op == '吟':
            self.io.write(to_han(get(a)))
        elif op == '字':
            self.io.write(self.chr(get(a)))
        elif op == '诵':
            self.io.write(self.text(get(a)))
        elif op == '行':
            self.io.write('\n')
        elif op == '清':
            self.io.clear()
        elif op == '问':
            t = self.io.read_line()
            if t is None:
                return 'wait'
            n = read_num(t)
            if n is None:
                raise VMError(f'所答非数：{t}')
            put_to(a, n)
        elif op == '读':
            c = self.io.read_char()
            if c is None:
                return 'wait'
            put_to(a, c)
        elif op == '阅':
            p, limit = get(a), get(b)
            if limit < 0:
                raise VMError('其数不可为负')
            t = self.io.read_line()
            if t is None:
                return 'wait'
            self.put(p, t[:limit])
        elif op == '卜':
            lo, hi = get(b), get(d)
            if hi < lo:
                raise VMError('卜之上限小于下限')
            put_to(a, random.randint(lo, hi))
        elif op == '历':
            t, k = time.localtime(), get(b)
            if not 0 <= k <= 5:
                raise VMError('历之目惟零至五')
            put_to(a, t[k])
        elif op == '候':
            self.delay = min(max(get(a), 0), 60000)
            result = 'sleep'
        elif op == '毕':
            self.done = True

        self.pc = nxt
        self.steps += 1
        if self.pc >= len(self.code):
            self.done = True
        return 'done' if self.done else result

# ==================== 范文 ====================
EXAMPLES = {
    '问安': '''※ 开卷第一：问安于世
书　「天地玄黄，宇宙洪荒。」。
行。
书“善哉，世界！”。
行。
毕。
''',
    '九九歌': '''※ 内外相环，以成九九
令　甲，一。
外：
　令　乙，一。
内：
　书　乙。
　书　「×」。
　书　甲。
　书　「＝」。
　令　丙，甲。
　乘　丙，乙。
　书　丙。
　书　「　」。
　加　乙，一。
　较　乙，甲。
　不大跃　内。
　行。
　加　甲，一。
　较　甲，九。
　不大跃　外。
毕。
''',
    '阶乘': '''※ 问一数，自召以求其阶乘
书　「请示一数（至十八）：」。
问　甲。
召　阶乘。
书　「阶乘为：」。
书　乙。
行。
毕。

阶乘：　※ 甲受其数，乙载其果
　较　甲，一。
　大跃　递归。
　令　乙，一。
　归。
递归：
　压　甲。
　减　甲，一。
　召　阶乘。
　弹　甲。
　乘　乙，甲。
　归。
''',
    '列序': '''※ 浮沤之法：大者渐沉，以观府库
藏　数列，六十四，二十五，十二，二十二，十一，九十，三。
藏　题，「排序既毕：」。
令　庚，七。　　　　※ 凡七数
令　甲，庚。
外：
　减　甲，一。
　较　甲，零。
　不大跃　示。
　令　乙，数列。
　令　丙，零。
内：
　令　丁，【乙】。
　令　戊，【乙加一】。
　较　丁，戊。
　不大跃　过。
　令　【乙】，戊。
　令　【乙加一】，丁。
过：
　加　乙，一。
　加　丙，一。
　较　丙，甲。
　小跃　内。
　跃　外。
示：
　诵　题。
　令　丙，零。
印：
　书　【数列加丙】。
　书　「　」。
　加　丙，一。
　较　丙，庚。
　小跃　印。
　行。
毕。
''',
    '应声': '''※ 逐字而读，如声应响
书　「请赐一言：」。
再：
　读　甲。
　较　甲，十。　　※ 换行之码为十
　等跃　终。
　字　甲。
　跃　再。
终：
　行。
毕。
''',
    '射覆': '''※ 卜一数于百内，令客射之
定　上限，一百。
卜　甲，一，上限。
令　丙，七。　　　※ 凡七射
书“百内藏一数，容君七射。”
行。
再：
书“请射：”
问　乙。
较　乙，甲。
等跃　中。
大跃　高。
书“失之于下。”
跃　续。
高：
书“失之于高。”
续：
行。
循　丙，再。
书“七射俱失，所覆者”
吟　甲。
书“也。”
行。
毕。
中：
书“善！一发中的。”
行。
毕。
''',
    '名帖': '''※ 受名、计字、观时
藏　名，空二十一。
书“敢问尊姓大名：”
阅　名，二十。
量　甲，名。
书“幸会，”
诵　名。
书“君。大名凡”
吟　甲。
书“字。”
行。
历　乙，零。
书“时维公元”
吟　乙。
书“年。”
行。
''',
    '算式': '''※ 运算以汉字书之，括以（）或【】
藏　数列，三，一，四，一，五。
藏　尾，零。
定　个数，（尾减数列）。
令　甲，（二加三乘四）。
书“二加三乘四得”，甲。
行。
书“二之十次幂得”，（二幂十）。
行。
书“末一数为”，【数列加个数减一】。
行。
毕。
''',
}

# ==================== 设置与主题 ====================
VERSION = '二点二'
CONFIG = os.path.join(os.path.expanduser('~'), '.duyan.json')
DEFAULT_SYMBOLS = '， 。 ： “” ‘’ 「」 『』 【】 （） ※ 空 加 减 乘 除 余 甲 乙 丙 丁 戊 己 庚 辛'
DEFAULTS = {
    'theme': '素笺', 'font': '', 'size': 12, 'line_numbers': True, 'symbol_bar': True, 'status_bar': True,
    'highlight': True, 'current_line': True, 'wrap': False, 'symbols': DEFAULT_SYMBOLS,
    'auto_indent': True, 'indent': 2, 'auto_pair': True, 'auto_full': False,
    'restore_last': True, 'autosave': 0, 'save_before_run': False, 'backup': False,
    'clear_before_run': True, 'speed': 0, 'step_limit': 0, 'on_top': False, 'finish_note': False,
    'advanced': False, 'mem_cells': 64, 'mem_chars': False,
    'path': '', 'recent': [],
}
THEMES = {
    '素笺': dict(bg='#ffffff', fg='#1c1c1c', side='#f1f1f1', dim='#777777', op='#a8321f', reg='#1f4e9c', str='#2e7d32',
               com='#8a8a8a', lab='#8a5a00', expr='#7b2d8e', cur='#ffe680', bad='#ffc9c0', line='#f3f6fb', sel='#b9d4f5'),
    '青简': dict(bg='#eef0dc', fg='#2a2f1f', side='#dfe3c6', dim='#6d735a', op='#8f2f1d', reg='#1d4f6e', str='#35682d',
               com='#7f8468', lab='#7a4f00', expr='#6a3478', cur='#f2d879', bad='#efb7a8', line='#e4e8cc', sel='#bccf9d'),
    '墨夜': dict(bg='#1e1f22', fg='#dcdcd4', side='#2a2b2f', dim='#85878d', op='#ff8a72', reg='#82b4ff', str='#9ccc8a',
               com='#7d8087', lab='#e5b567', expr='#d49bea', cur='#5a4b16', bad='#6b2b26', line='#27292e', sel='#3d5578'),
}
FONT_CHOICES = ['NSimSun', '新宋体', '等线', '微软雅黑', 'Noto Sans Mono CJK SC', 'PingFang SC', 'Songti SC']
TOKEN_RE = re.compile(r'(※.*$|「[^」]*」?|『[^』]*』?|“[^”]*”?|‘[^’]*’?|[\s，、。：【】（）＋－]+)')
EXPR_WORDS = re.compile('左移|右移|[加减乘除余幂与或异＋－]')
PROTECT_RE = re.compile(r'(※.*|「[^」\n]*」|『[^』\n]*』|“[^”\n]*”|‘[^’\n]*’|"[^"\n]*"|\'[^\'\n]*\')')
AUTO_PAIRS = {'“': '”', '‘': '’', '「': '」', '『': '』', '【': '】', '（': '）'}
HALF_MAP = {',': '，', '.': '。', ':': '：', ';': '※', '[': '【', ']': '】', '(': '（', ')': '）', '"': '“', "'": '‘',
            '+': '加', '*': '乘', '/': '除', '%': '余', '-': '减', ' ': '　'}


def load_config():
    cfg = dict(DEFAULTS)
    try:
        with open(CONFIG, encoding='utf-8') as f:
            saved = json.load(f)
        for key, value in saved.items():
            if key in cfg and (type(value) is type(cfg[key]) or (key == 'path' and value is None)):
                cfg[key] = value or '' if key == 'path' else value
    except (OSError, ValueError, AttributeError):
        pass
    if cfg['theme'] not in THEMES:
        cfg['theme'] = '素笺'
    cfg['size'] = min(max(cfg['size'], 8), 36)
    cfg['indent'] = min(max(cfg['indent'], 1), 8)
    return cfg


def to_full_width(source):
    """半角化全角；引文与批注之内不改"""
    parts = PROTECT_RE.split(source)
    for i, t in enumerate(parts):
        if i % 2:
            if t[0] == '"':
                parts[i] = f'“{t[1:-1]}”'
            elif t[0] == "'":
                parts[i] = f'‘{t[1:-1]}’'
            continue
        t = re.sub(r'(^|[【（，,\s])-(?=[0-9０-９零一二两三四五六七八九十百千万])', r'\1负', t)
        t = re.sub('[0-9０-９]{1,15}', lambda m: to_han(int(m.group())), t)
        t = ''.join(HALF_MAP.get(c, c) for c in t)
        parts[i] = re.sub('[!-~]', lambda m: chr(ord(m.group()) + 0xFEE0), t)
    return ''.join(parts)


def scrolled_text(parent, **kw):
    box = tk.Frame(parent)
    text = tk.Text(box, relief='flat', borderwidth=0, **kw)
    bar = ttk.Scrollbar(box, command=text.yview)
    text.configure(yscrollcommand=bar.set)
    bar.pack(side='right', fill='y')
    text.pack(side='left', fill='both', expand=True)
    return box, text


def popup(menu, event):
    try:
        menu.tk_popup(event.x_root, event.y_root)
    finally:
        menu.grab_release()


def bind_context(widget, handler):
    events = ['<Button-3>', '<Shift-F10>']
    if sys.platform == 'darwin':
        events += ['<Button-2>', '<Control-Button-1>']
    for event in events:
        widget.bind(event, handler)
    if sys.platform == 'win32':
        widget.bind('<App>', handler)


FONT_NAMES = {
    'SimSun': '宋体', 'NSimSun': '新宋体', 'SimHei': '黑体', 'KaiTi': '楷体', 'FangSong': '仿宋', 'DengXian': '等线',
    'Microsoft YaHei': '微软雅黑', 'Microsoft JhengHei': '微软正黑', 'MingLiU': '细明体', 'YouYuan': '幼圆', 'LiSu': '隶书',
    'PingFang SC': '苹方', 'Songti SC': '华文宋体', 'Noto Sans CJK SC': '思源黑体', 'Noto Serif CJK SC': '思源宋体',
    'Noto Sans Mono CJK SC': '思源等宽', 'Consolas': '康索拉斯', 'Courier New': '库里尔',
}


def font_table(root):
    """汉名 → 字体之实名"""
    table = {'（自择）': ''}
    for family in sorted(set(tkfont.families(root))):
        label = FONT_NAMES.get(family, family)
        if not family.startswith('@') and not re.search('[A-Za-z]', label):
            table.setdefault(label, family)
    return table


def system_reason(error):
    """系统之报错多为外文，译之"""
    if isinstance(error, PermissionError):
        return '无权为此'
    if isinstance(error, FileNotFoundError):
        return '无此卷或此径'
    return '系统有阻'


class SymbolBar(tk.Frame):
    """符号栏：窗窄则自动换行"""

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app, self.buttons, self.last = app, [], None
        self.bind('<Configure>', lambda e: self.arrange(e.width))

    def fill(self, symbols):
        for b in self.buttons:
            b.destroy()
        self.buttons = [tk.Button(self, text=s, relief='flat', borderwidth=0, padx=6, pady=1, takefocus=0,
                                  font=self.app.small, command=lambda s=s: self.app.insert_symbol(s))
                        for s in symbols]
        self.last = None
        self.update_idletasks()
        self.arrange(self.winfo_width())

    def arrange(self, width):
        x = y = row = 0
        spots = []
        for b in self.buttons:
            w, h = b.winfo_reqwidth(), b.winfo_reqheight()
            if x and x + w > max(width, 100):
                x, y = 0, y + row
            spots.append((x, y))
            x, row = x + w, h
        if spots == self.last:
            return
        self.last = spots
        for b, (bx, by) in zip(self.buttons, spots):
            b.place(x=bx, y=by)
        self.configure(height=y + row)


# ==================== 运行窗口 ====================
class Console(tk.Toplevel):
    """仿 IDLE Shell，于文末直接作答"""

    def __init__(self, app):
        super().__init__(app.root)
        self.app = app
        self.waiting = False
        self.detail_shown = False
        self.protocol('WM_DELETE_WINDOW', self.close)
        self.minsize(app.px(420), app.px(300))
        self.geometry(app.size_text(720, 480))

        menubar = tk.Menu(self)
        run = tk.Menu(menubar, tearoff=0)
        run.add_command(label='通篇施行', accelerator='功能五', command=app.run)
        run.add_command(label='逐句徐行', accelerator='功能十', command=app.step)
        run.add_command(label='中道而止', accelerator='退出键', command=app.stop)
        menubar.add_cascade(label='施行', menu=run)
        edit = tk.Menu(menubar, tearoff=0)
        edit.add_command(label='抄录所选', accelerator='控＋西', command=lambda: self.out.event_generate('<<Copy>>'))
        edit.add_command(label='全选', command=self.select_all)
        edit.add_command(label='藏回音为文', command=self.export_output)
        edit.add_command(label='拂拭回音', command=self.clear)
        menubar.add_cascade(label='修订', menu=edit)
        menubar.add_cascade(label='设置', menu=app.settings_menu(menubar))
        window = tk.Menu(menubar, tearoff=0)
        window.add_command(label='返编辑之窗', command=app.focus_editor)
        menubar.add_cascade(label='窗牖', menu=window)
        self.config(menu=menubar)

        self.status = tk.Label(self, anchor='e', padx=8)
        self.status.pack(side='bottom', fill='x')
        self.panes = tk.PanedWindow(self, orient='horizontal', sashwidth=5, borderwidth=0)
        self.panes.pack(fill='both', expand=True)
        box, self.out = scrolled_text(self.panes, font=app.mono, wrap='char', padx=8, pady=6, width=20, height=5)
        self.panes.add(box, stretch='always', minsize=app.px(240), width=app.px(420))
        self.out.mark_set('inputstart', '1.0')
        self.out.mark_gravity('inputstart', 'left')
        self._guard()
        self.out.bind('<Return>', self.on_return)
        self.out.bind('<KP_Enter>', self.on_return)
        self.out.bind('<KeyPress>', self.on_key)
        self.context = tk.Menu(self, tearoff=0)
        for label, action in (('抄录', lambda: self.out.event_generate('<<Copy>>')),
                              ('粘附', lambda: self.out.event_generate('<<Paste>>')), ('全选', self.select_all),
                              ('藏回音为文', self.export_output), ('拂拭回音', self.clear), ('中道而止', app.stop)):
            self.context.add_command(label=label, command=action)
        bind_context(self.out, lambda e: popup(self.context, e))
        app.bind_run_keys(self)

        self.detail = tk.Frame(self.panes)
        self.views = {}
        for key, title, height in (('reg', '八干与行状', 8), ('mem', '府库与叠', 9), ('list', '勘定清单', 7)):
            tk.Label(self.detail, text=title, anchor='w').pack(fill='x', padx=4)
            box, text = scrolled_text(self.detail, font=app.small, height=height, width=30,
                                      wrap='word' if key == 'mem' else 'none', state='disabled')
            box.pack(fill='both', expand=True, padx=4, pady=(0, 4))
            self.views[key] = text
        self.apply_settings()
        self.show_detail()

    def apply_settings(self):
        c = THEMES[self.app.cfg['theme']]
        for w in [self.out] + list(self.views.values()):
            w.configure(background=c['bg'], foreground=c['fg'], insertbackground=c['fg'], selectbackground=c['sel'])
        self.out.tag_configure('error', foreground=c['op'])
        self.out.tag_configure('info', foreground=c['reg'])
        self.out.tag_configure('input', foreground=c['str'])
        self.attributes('-topmost', self.app.cfg['on_top'])

    def _guard(self):
        """拦截增删：惟待答时，可改 inputstart 之后"""
        w = self.out
        self._orig = w._w + '_orig'
        w.tk.call('rename', w._w, self._orig)

        def proxy(cmd, *args):
            try:
                if cmd in ('insert', 'delete', 'replace'):
                    if not self.waiting or w.tk.getboolean(w.tk.call(self._orig, 'compare', args[0], '<', 'inputstart')):
                        return ''
                return w.tk.call((self._orig, cmd) + args)
            except tk.TclError:
                return ''

        w.tk.createcommand(w._w, proxy)

    def raw(self, *args):
        return self.out.tk.call((self._orig,) + args)

    def write(self, text, tag=''):
        self.raw('insert', 'end-1c', text, tag)
        extra = int(self.out.tk.call(self._orig, 'count', '-chars', '1.0', 'end-1c') or 0) - 100000
        if extra > 0:
            self.raw('delete', '1.0', f'1.0+{extra + 40000}c')
        self.out.see('end')

    def clear(self):
        self.raw('delete', '1.0', 'end')
        self.out.mark_set('inputstart', 'end-1c')

    def select_all(self):
        self.out.tag_add('sel', '1.0', 'end-1c')

    def export_output(self):
        path = filedialog.asksaveasfilename(parent=self, title='藏回音', initialfile=self.app.name + '回音.txt',
                                            defaultextension='.txt', filetypes=[('文本', '*.txt')])
        if path:
            self.app.write_file(path, self.out.get('1.0', 'end-1c'))

    def ask(self):
        self.waiting = True
        self.out.mark_set('inputstart', 'end-1c')
        self.out.mark_set('insert', 'end-1c')
        self.deiconify()
        self.lift()
        self.out.focus_force()
        self.out.see('end')

    def on_key(self, event):
        if self.waiting and event.char and event.char.isprintable() and self.out.compare('insert', '<', 'inputstart'):
            self.out.mark_set('insert', 'end-1c')

    def on_return(self, event=None):
        if event is not None and event.state & 0x4:
            self.app.run()
            return 'break'
        if self.waiting:
            line = self.out.get('inputstart', 'end-1c')
            self.out.tag_add('input', 'inputstart', 'end-1c')
            self.raw('insert', 'end-1c', '\n')
            self.waiting = False
            self.app.answer(line)
        return 'break'

    def show_detail(self):
        want = self.app.advanced.get()
        if want == self.detail_shown:
            return
        app = self.app
        if want:
            self.panes.add(self.detail, minsize=app.px(260))
            self.minsize(app.px(640), app.px(420))
            self.geometry(app.size_text(980, 620))
        else:
            self.panes.forget(self.detail)
            self.minsize(app.px(420), app.px(300))
            self.geometry(app.size_text(720, 480))
        self.detail_shown = want

    def fill(self, key, content):
        w = self.views[key]
        if w.get('1.0', 'end-1c') == content:
            return
        top = w.yview()[0]
        w.configure(state='normal')
        w.delete('1.0', 'end')
        w.insert('1.0', content)
        w.configure(state='disabled')
        w.yview_moveto(top)

    def close(self):
        self.app.halt()
        self.app.paint()
        self.refresh()
        self.withdraw()

    def refresh(self):
        app, vm = self.app, self.app.vm
        if not vm:
            state = '静候君命'
        else:
            mood = '事毕' if vm.done else '恭候赐答' if self.waiting else '方行' if app.running else '暂驻'
            state = f'已行{to_han(vm.steps)}步　较果：{"小等大"[vm.cmp + 1]}　{mood}'
        self.status.config(text=state)
        self.title(f'回音 - 《{app.name}》')
        if not self.detail_shown:
            return
        regs = [vm.reg[i] if vm else 0 for i in range(8)]
        self.fill('reg', '\n'.join(f'{r}　{to_han(v)}' for r, v in zip(REGS, regs)))
        mem = ''
        if vm:
            def cell(v):
                if app.cfg['mem_chars'] and (0x3000 <= v <= 0x9FFF or 0xFF00 <= v <= 0xFF5E):
                    return chr(v)
                return to_han(v)
            for i in range(0, app.cfg['mem_cells'], 8):
                mem += '%s│%s\n' % (to_han(i).ljust(5, '　'), '　'.join(map(cell, vm.mem[i:i + 8])))
            mem += '叠：' + '　'.join(map(to_han, vm.stack[-20:]))
        self.fill('mem', mem)
        self.fill('list', listing(app.program) if app.program else '尚未勘校')


# ==================== 固定大小之窗 ====================
class Dialog(tk.Toplevel):
    """附属之窗：大小固定，无放大缩小之钮"""

    def __init__(self, app, title, width, height):
        super().__init__(app.root)
        self.withdraw()
        self.app = app
        self.title(title)
        self.transient(app.root)
        self.resizable(False, False)
        w = min(app.px(width), self.winfo_screenwidth() - 40)
        h = min(app.px(height), self.winfo_screenheight() - 80)
        app.root.update_idletasks()
        x = app.root.winfo_rootx() + (app.root.winfo_width() - w) // 2
        y = app.root.winfo_rooty() + (app.root.winfo_height() - h) // 2
        x = max(0, min(x, self.winfo_screenwidth() - w))
        y = max(0, min(y, self.winfo_screenheight() - h - 60))
        self.geometry(f'{w}x{h}+{x}+{y}')
        self.bind('<Escape>', lambda e: self.destroy())
        self.deiconify()


class SettingsDialog(Dialog):
    SPEEDS = {'迅疾': 0, '稍缓（十毫秒一步）': 10, '徐行（百毫秒一步）': 100, '观步（半秒一步）': 500}
    LIMITS = {'不限': 0, '十万步': 100000, '百万步': 1000000, '千万步': 10000000}
    SAVES = {'不自藏': 0, '每一分钟': 1, '每五分钟': 5, '每十分钟': 10}
    CELLS = {'六十四格': 64, '一百二十八格': 128, '二百五十六格': 256, '五百一十二格': 512}

    def __init__(self, app, page=0):
        super().__init__(app, '设置', 520, 500)
        self.vars = {}
        buttons = ttk.Frame(self)
        buttons.pack(side='bottom', fill='x', padx=10, pady=8)
        ttk.Button(buttons, text='复其初', command=self.reset).pack(side='left')
        for label, action in (('作罢', self.destroy), ('施用', self.apply), ('定', self.confirm)):
            ttk.Button(buttons, text=label, command=action, width=8).pack(side='right', padx=3)
        self.book = ttk.Notebook(self)
        self.book.pack(fill='both', expand=True, padx=10, pady=(10, 0))

        p = self.page('观瞻')
        self.combo(p, '配色', 'theme', list(THEMES))
        fonts = font_table(self)
        if app.cfg['font'] not in fonts.values():
            app.cfg['font'] = ''
        self.choice(p, '字体', 'font', fonts)
        self.choice(p, '字号', 'size', {to_han(n): n for n in range(8, 37)})
        for key, label in (('line_numbers', '显行号'), ('symbol_bar', '显符号栏'), ('status_bar', '显状态栏'),
                           ('highlight', '以色别语法'), ('current_line', '映现光标所在之行'), ('wrap', '长行自折')):
            self.check(p, label, key)

        p = self.page('书写')
        self.check(p, '换行自缩进（标目之下亦缩）', 'auto_indent')
        self.choice(p, '缩进几格（全角）', 'indent', {to_han(n): n for n in range(1, 9)})
        self.check(p, '引号、括号自成双', 'auto_pair')
        self.check(p, '键入半角符号，即化为全角', 'auto_full')
        ttk.Label(p, text='符号栏之内容（以空格相隔，「空」为全角空格）').pack(anchor='w', pady=(12, 2))
        self.symbols = tk.Text(p, height=4, wrap='char', font=app.small)
        self.symbols.pack(fill='x')
        self.symbols.insert('1.0', app.cfg['symbols'])

        p = self.page('卷帙')
        self.check(p, '启动时续开前卷', 'restore_last')
        self.choice(p, '自行藏卷（限已命名之卷）', 'autosave', self.SAVES)
        self.check(p, '施行之前先藏卷', 'save_before_run')
        self.check(p, '藏卷时留旧稿为 .bak', 'backup')
        ttk.Button(p, text='清除近阅之录', command=app.clear_recent).pack(anchor='w', pady=10)

        p = self.page('施行')
        self.check(p, '施行前拂拭回音', 'clear_before_run')
        self.choice(p, '施行之速', 'speed', self.SPEEDS)
        self.choice(p, '步数之限（防无尽之环）', 'step_limit', self.LIMITS)
        self.check(p, '回音之窗恒居于上', 'on_top')
        self.check(p, '事毕则书一语相告', 'finish_note')

        p = self.page('高级')
        self.check(p, '显示汇编详情', 'advanced')
        self.choice(p, '府库所示之数', 'mem_cells', self.CELLS)
        self.check(p, '府库中之汉字以字示之', 'mem_chars')
        ttk.Label(p, text=f'设置存于：{CONFIG}', wraplength=app.px(460)).pack(anchor='w', pady=(20, 0))
        self.book.select(page)

    def page(self, title):
        frame = ttk.Frame(self.book, padding=14)
        self.book.add(frame, text=f' {title} ')
        return frame

    def row(self, parent, label):
        row = ttk.Frame(parent)
        row.pack(fill='x', pady=3)
        ttk.Label(row, text=label).pack(side='left')
        return row

    def check(self, parent, label, key):
        var = tk.BooleanVar(self, value=self.app.cfg[key])
        ttk.Checkbutton(parent, text=label, variable=var).pack(anchor='w', pady=3)
        self.vars[key] = (var, var.get)

    def spin(self, parent, label, key, low, high):
        var = tk.StringVar(self, value=str(self.app.cfg[key]))
        ttk.Spinbox(self.row(parent, label), from_=low, to=high, textvariable=var, width=6).pack(side='right')

        def read():
            try:
                return min(max(int(var.get()), low), high)
            except ValueError:
                return DEFAULTS[key]
        self.vars[key] = (var, read)

    def combo(self, parent, label, key, values):
        var = tk.StringVar(self, value=self.app.cfg[key] or values[0])
        ttk.Combobox(self.row(parent, label), values=values, textvariable=var, state='readonly',
                     width=24).pack(side='right')
        self.vars[key] = (var, lambda: '' if var.get() == '（自择）' else var.get())

    def choice(self, parent, label, key, table):
        names = {v: k for k, v in table.items()}
        var = tk.StringVar(self, value=names.get(self.app.cfg[key], next(iter(table))))
        ttk.Combobox(self.row(parent, label), values=list(table), textvariable=var, state='readonly',
                     width=22).pack(side='right')
        self.vars[key] = (var, lambda: table[var.get()])

    def apply(self):
        for key, (_, read) in self.vars.items():
            self.app.cfg[key] = read()
        self.app.cfg['symbols'] = ' '.join(self.symbols.get('1.0', 'end').split()) or DEFAULT_SYMBOLS
        self.app.apply_settings()

    def confirm(self):
        self.apply()
        self.destroy()

    def reset(self):
        if messagebox.askyesno('设置', '诸项皆复其初乎？', parent=self):
            keep = {k: self.app.cfg[k] for k in ('path', 'recent')}
            self.app.cfg.update(DEFAULTS, **keep)
            self.app.apply_settings()
            self.destroy()


class FindDialog(Dialog):
    def __init__(self, app):
        super().__init__(app, '寻与易', 420, 130)
        self.find, self.repl = tk.StringVar(self), tk.StringVar(self)
        grid = ttk.Frame(self, padding=10)
        grid.pack(fill='both', expand=True)
        for row, (label, var) in enumerate((('寻', self.find), ('易为', self.repl))):
            ttk.Label(grid, text=label).grid(row=row, column=0, sticky='w', pady=3)
            entry = ttk.Entry(grid, textvariable=var)
            entry.grid(row=row, column=1, columnspan=3, sticky='ew', padx=(8, 0))
            if not row:
                entry.focus_set()
                entry.bind('<Return>', lambda e: self.next())
        grid.columnconfigure(1, weight=1)
        grid.columnconfigure(2, weight=1)
        grid.columnconfigure(3, weight=1)
        for col, (label, action) in enumerate((('寻下一处', self.next), ('易此处', self.one), ('尽易之', self.all)), 1):
            ttk.Button(grid, text=label, command=action).grid(row=2, column=col, pady=(8, 0), padx=2)

    def next(self):
        src, word = self.app.src, self.find.get()
        if not word:
            return False
        start = src.index('sel.last') if src.tag_ranges('sel') else src.index('insert')
        pos = src.search(word, start, stopindex='end') or src.search(word, '1.0', stopindex='end')
        if not pos:
            messagebox.showinfo('寻与易', '遍寻不得。', parent=self)
            return False
        end = f'{pos}+{len(word)}c'
        src.tag_remove('sel', '1.0', 'end')
        src.tag_add('sel', pos, end)
        src.mark_set('insert', end)
        src.see(pos)
        return True

    def one(self):
        src = self.app.src
        if not self.app.binary and src.tag_ranges('sel') and src.get('sel.first', 'sel.last') == self.find.get():
            start = src.index('sel.first')
            src.delete('sel.first', 'sel.last')
            src.insert(start, self.repl.get())
            src.mark_set('insert', f'{start}+{len(self.repl.get())}c')
        self.next()

    def all(self):
        word = self.find.get()
        if not word or self.app.binary:
            return
        text = self.app.source()
        count = text.count(word)
        if count:
            self.app.replace_all(text.replace(word, self.repl.get()))
        messagebox.showinfo('寻与易', f'凡易{to_han(count)}处。', parent=self)


class GotoDialog(Dialog):
    def __init__(self, app):
        super().__init__(app, '往某行', 280, 90)
        self.var = tk.StringVar(self)
        frame = ttk.Frame(self, padding=10)
        frame.pack(fill='both', expand=True)
        ttk.Label(frame, text='行数（汉字或数码）').pack(anchor='w')
        entry = ttk.Entry(frame, textvariable=self.var)
        entry.pack(side='left', fill='x', expand=True, pady=6)
        entry.bind('<Return>', lambda e: self.go())
        entry.focus_set()
        ttk.Button(frame, text='往', command=self.go, width=6).pack(side='left', padx=(6, 0))

    def go(self):
        n = read_num(self.var.get())
        if n and n > 0:
            self.app.src.mark_set('insert', f'{n}.0')
            self.app.src.see('insert')
            self.app.src.focus_set()
            self.app.update_status()
            self.destroy()


# ==================== 凡例 ====================
# 每章：('p', 文) 叙述 / ('c', 码) 示例 / ('t', [(令, 用法, 释义)]) 表
MANUAL = [
    ('书写之法', [
        ('p', '一行一令。汉字相接者须隔以空；汉字与符号相邻者，可径书之。诸事以「，」分之，句末之「。」可略。'),
        ('c', '令　甲，十。　　※ 此后皆批注\n书“善”\n循环：　　　　　※ 标目以「：」收之\n　　跃　循环'),
        ('p', '引文用“ ”或「 」，单字用‘ ’或『 』。数可书汉字（三百零五、负七）或全角数码。'),
    ]),
    ('八干与府库', [
        ('p', '八干者，甲乙丙丁戊己庚辛，犹他书之寄存器也。府库凡四千零九十六格，以【】取之。'),
        ('t', [('藏', '藏　名，三，五', '藏数于库，名即首址'), ('藏', '藏　名，“文”', '藏文，以零收尾'),
               ('藏', '藏　名，空十', '虚设十格'), ('定', '定　名，值', '立常数，不占府库')]),
        ('c', '【甲】　　【数列加丙】　　【甲减一】'),
    ]),
    ('运算式', [
        ('p', '凡取值之处，可书运算式，括以（）；【】之内亦然。式中之符皆以汉字书之。'),
        ('t', [('幂', '（二幂十）', '乘方，先于诸运算'), ('乘 除 余', '（甲乘三）', '乘、整除、取余'),
               ('加 减', '（甲加乙减一）', '次于乘除'), ('左移 右移', '（一左移四）', '移位'),
               ('与', '（甲与十五）', '按位与'), ('异', '（甲异乙）', '按位异或'), ('或', '（甲或乙）', '按位或，居末')]),
        ('c', '令　甲，（二加三乘四）　　※ 得十四\n令　乙，（（二加三）乘四）　※ 得二十\n书　【数列加（丙乘二）】\n定　个数，（尾减首）'),
    ]),
    ('算术之令', [
        ('t', [('令', '令　甲，乙', '以乙赋甲'), ('易', '易　甲，乙', '互换'), ('加 减 乘', '加　甲，乙', '结果存于甲'),
               ('除 余 幂', '除　甲，乙', '整除、取余、乘方'), ('取大 取小', '取大　甲，乙', '留其大者、小者'),
               ('增 损', '增　甲', '加一、减一'), ('反 绝', '反　甲', '易其正负、取绝对'), ('根', '根　甲', '开方取整'),
               ('与 或 异', '与　甲，乙', '位运算'), ('非', '非　甲', '按位取反'), ('左移 右移', '左移　甲，二', '移位')]),
    ]),
    ('较与跃', [
        ('p', '先「较」而后「跃」。标目即跃之所往。'),
        ('t', [('较', '较　甲，乙', '比较二数'), ('跃', '跃　目', '必往'), ('等跃 异跃', '等跃　目', '相等、不等则往'),
               ('大跃 小跃', '大跃　目', '甲大于、小于乙则往'), ('不大跃', '不大跃　目', '不大于则往'),
               ('不小跃', '不小跃　目', '不小于则往'), ('循', '循　甲，目', '甲损一，犹大于零则往')]),
        ('c', '令　丙，三\n再：书“善”\n循　丙，再'),
    ]),
    ('叠与召', [
        ('t', [('压', '压　值', '置于叠顶'), ('弹', '弹　甲', '取叠顶'), ('备', '备', '八干尽入叠'),
               ('复', '复', '尽复八干'), ('召', '召　目', '召子程'), ('归', '归', '返于召处')]),
        ('c', '召　问好\n毕\n问好：书“幸会”\n归'),
    ]),
    ('文字之令', [
        ('t', [('抄', '抄　彼址，此址，格数', '复制若干格'), ('填', '填　址，值，格数', '以一值填之'),
               ('量', '量　甲，址', '计字数'), ('校', '校　址，址', '较二文，继以跃'),
               ('析', '析　甲，址', '文化为数'), ('化', '化　址，数', '数化为汉字之文')]),
    ]),
    ('出入', [
        ('t', [('书', '书　数或文，…', '可连书数事'), ('吟', '吟　数', '以汉字出之'), ('字', '字　字码', '出一字'),
               ('诵', '诵　址', '出库中之文'), ('行', '行', '换行'), ('清', '清', '拭去回音'),
               ('问', '问　甲', '得一数'), ('读', '读　甲', '得一字，换行为十'),
               ('阅', '阅　址，限字数', '得一行；库中须备限数加一格')]),
    ]),
    ('杂令', [
        ('t', [('卜', '卜　甲，下限，上限', '得其间一数'), ('历', '历　甲，目', '零年 一月 二日 三时 四分 五秒'),
               ('候', '候　毫秒', '暂驻片时'), ('毕', '毕', '终篇')]),
    ]),
    ('快捷之键', [
        ('p', '「控」者控制键，「档」者上档键，皆在键盘左下；功能键在上排。字母之键，以音译名之。'),
        ('t', [('功能五', '亦可 控＋回车', '通篇施行'), ('功能十', '', '逐句徐行'), ('退出键', '', '中道而止'),
               ('控＋恩', '', '开新篇'), ('控＋欧', '', '启旧卷'), ('控＋艾斯', '', '藏卷'),
               ('控＋艾弗', '', '寻与易'), ('控＋吉', '', '往某行'), ('控＋丘', '', '批注或去批注'),
               ('控＋滚轮', '', '缩放字号'), ('右键', '', '唤出便捷之单'), ('点行号', '可拖动', '选取整行')]),
        ('p', '原稿之卷，其缀曰 .牍；铸成之简，其缀曰 .简。'),
    ]),
]


class HelpDialog(Dialog):
    def __init__(self, app):
        super().__init__(app, '凡例', 860, 580)
        c = THEMES[app.cfg['theme']]
        top = ttk.Frame(self, padding=(10, 8))
        top.pack(fill='x')
        ttk.Label(top, text='检索').pack(side='left')
        self.query = tk.StringVar(self)
        entry = ttk.Entry(top, textvariable=self.query, width=24)
        entry.pack(side='left', padx=8)
        entry.bind('<Return>', lambda e: self.search())
        ttk.Button(top, text='寻', command=self.search, width=5).pack(side='left')
        self.found = ttk.Label(top, text='')
        self.found.pack(side='left', padx=10)

        body = tk.Frame(self)
        body.pack(fill='both', expand=True)
        self.index = tk.Listbox(body, width=12, font=app.ui_font, relief='flat', borderwidth=0, activestyle='none',
                                highlightthickness=0, exportselection=False, background=c['side'],
                                foreground=c['fg'], selectbackground=c['op'], selectforeground='#ffffff')
        self.index.pack(side='left', fill='y', ipadx=4)
        for title, _ in MANUAL:
            self.index.insert('end', ' ' + title)
        self.index.bind('<<ListboxSelect>>', lambda e: self.index.curselection()
                        and self.show(self.index.curselection()[0]))
        box, t = scrolled_text(body, font=app.ui_font, wrap='word', padx=22, pady=14, cursor='arrow',
                               background=c['bg'], foreground=c['fg'], selectbackground=c['sel'], width=20)
        box.pack(side='left', fill='both', expand=True)
        self.text = t
        title_font = app.ui_font.copy()
        title_font.configure(size=18, weight='bold')
        bold = app.ui_font.copy()
        bold.configure(weight='bold')
        self.fonts = (title_font, bold)          # 持有之，免为回收
        t.tag_configure('title', font=title_font, foreground=c['op'], spacing3=12)
        t.tag_configure('p', spacing1=4, spacing2=5, spacing3=8)
        t.tag_configure('code', font=app.mono, background=c['side'], lmargin1=12, lmargin2=12, rmargin=12,
                        spacing1=3, spacing3=3)
        stops = (app.px(130), app.px(360))
        t.tag_configure('row', tabs=stops, spacing1=6, spacing3=6, lmargin2=stops[1], wrap='word')
        t.tag_configure('stripe', background=c['line'])
        t.tag_configure('head', font=bold, foreground=c['dim'])
        t.tag_configure('cmd', font=bold, foreground=c['op'])
        t.tag_configure('use', foreground=c['reg'])
        t.tag_configure('hit', background=c['cur'])
        t.tag_raise('sel')
        self.current = 0
        self.show(0)

    def show(self, i):
        self.current = i
        title, blocks = MANUAL[i]
        self.index.selection_clear(0, 'end')
        self.index.selection_set(i)
        t = self.text
        t.configure(state='normal')
        t.delete('1.0', 'end')
        t.insert('end', title + '\n', 'title')
        for kind, content in blocks:
            if kind == 'p':
                t.insert('end', content + '\n', 'p')
            elif kind == 'c':
                t.insert('end', content + '\n', 'code')
                t.insert('end', '\n')
            else:
                t.insert('end', '令\t书法\t其义\n', ('row', 'head'))
                for n, (cmd, use, meaning) in enumerate(content):
                    extra = ('stripe',) if n % 2 == 0 else ()
                    t.insert('end', cmd, ('row', 'cmd') + extra, '\t', ('row',) + extra,
                             use, ('row', 'use') + extra, '\t' + meaning + '\n', ('row',) + extra)
                t.insert('end', '\n')
        t.configure(state='disabled')
        self.mark()

    def mark(self):
        word, t = self.query.get().strip(), self.text
        t.tag_remove('hit', '1.0', 'end')
        pos = '1.0'
        while word:
            pos = t.search(word, pos, stopindex='end')
            if not pos:
                break
            end = f'{pos}+{len(word)}c'
            t.tag_add('hit', pos, end)
            pos = end
        if t.tag_ranges('hit'):
            t.see('hit.first')

    def search(self):
        word = self.query.get().strip()
        if not word:
            return self.mark()
        hits = [i for i, (title, blocks) in enumerate(MANUAL) if word in title + str(blocks)]
        if not hits:
            self.found.config(text='遍寻不得')
            return self.mark()
        later = [i for i in hits if i > self.current]
        target = self.current if self.found.cget('text') == '' and self.current in hits else (later or hits)[0]
        self.found.config(text=f'见于{to_han(len(hits))}章，再按「寻」看下一章')
        self.show(target)


ABOUT = [
    ('缘起', '牍言者，以文言书汇编之语也。取简牍之意：一行一令，如书于简。欲使学者观机器运行之理，而不失汉字之雅。'),
    ('宗旨', '此器仅供学习交流之用，不以牟利。不得售卖，亦不得假之以求利。'),
    ('作者', '麦稞落工作室（二零二零－二零二六）出品，\n布喇谷制作。'),
    ('器用', '以派森语及特金特图库造之，兼备编辑、勘校、施行三事。\n原稿曰 .牍，铸成曰 .简。'),
    ('须知', '是器不连网络，惟于君之主目录存一设置之卷（.duyan.json）。虽经试验，难保无误；紧要之稿，宜常藏而备之。若见舛讹，幸赐指正。'),
]


class AboutDialog(Dialog):
    def __init__(self, app):
        super().__init__(app, '关于', 520, 540)
        c = THEMES[app.cfg['theme']]
        self.configure(background=c['bg'])
        big = app.ui_font.copy()
        big.configure(size=30, weight='bold')
        bold = app.ui_font.copy()
        bold.configure(weight='bold')
        self.fonts = (big, bold)
        tk.Label(self, text='牍　言', font=big, bg=c['bg'], fg=c['op']).pack(pady=(18, 2))
        tk.Label(self, text=f'文言汇编编辑器　第{VERSION}版', font=app.ui_font, bg=c['bg'], fg=c['dim']).pack()
        tk.Frame(self, height=1, bg=c['dim']).pack(fill='x', padx=40, pady=12)
        ttk.Button(self, text='阖卷', command=self.destroy).pack(side='bottom', pady=12)
        t = tk.Text(self, font=app.ui_font, wrap='char', padx=30, pady=0, cursor='arrow', relief='flat',
                    borderwidth=0, background=c['bg'], foreground=c['fg'], highlightthickness=0, width=20, height=5)
        t.pack(fill='both', expand=True)
        t.tag_configure('h', font=bold, foreground=c['op'], spacing1=6)
        t.tag_configure('b', spacing2=4, lmargin1=0)
        for head, body in ABOUT:
            t.insert('end', head + '\n', 'h', body + '\n', 'b')
        t.configure(state='disabled')


# ==================== 文件关联（视窗系统） ====================
FILE_TYPES = (('.牍', 'MiCROSTUDIO.DuYan.Source', '牍言原稿'), ('.简', 'MiCROSTUDIO.DuYan.Binary', '牍言之简'))
CLASSES = 'Software\\Classes\\'


def launch_command():
    """返回（打开之命令，图标）"""
    if getattr(sys, 'frozen', False):                # 已打包为 exe
        return f'"{sys.executable}" "%1"', f'"{sys.executable}",0'
    runner = os.path.join(os.path.dirname(sys.executable), 'pythonw.exe')
    if not os.path.isfile(runner):
        runner = sys.executable
    return f'"{runner}" "{os.path.abspath(__file__)}" "%1"', f'"{runner}",0'


def notify_shell():
    try:
        import ctypes
        ctypes.windll.shell32.SHChangeNotify(0x08000000, 0, None, None)
    except Exception:
        pass


def associate_files():
    """写于当前用户之注册表，无须管理员之权"""
    import winreg

    def put(key, value, name=''):
        with winreg.CreateKey(winreg.HKEY_CURRENT_USER, CLASSES + key) as handle:
            winreg.SetValueEx(handle, name, 0, winreg.REG_SZ, value)

    command, icon = launch_command()
    for ext, prog, label in FILE_TYPES:
        put(prog, label)
        put(prog + '\\DefaultIcon', icon)
        put(prog + '\\shell\\open\\command', command)
        put(ext, prog)
        put(ext + '\\OpenWithProgids', '', prog)
    notify_shell()


def unassociate_files():
    import winreg
    root = winreg.HKEY_CURRENT_USER

    def remove(key):
        try:
            winreg.DeleteKey(root, CLASSES + key)
        except OSError:
            pass

    for ext, prog, _ in FILE_TYPES:
        for sub in ('\\shell\\open\\command', '\\shell\\open', '\\shell', '\\DefaultIcon', ''):
            remove(prog + sub)
        try:
            with winreg.OpenKey(root, CLASSES + ext + '\\OpenWithProgids', 0, winreg.KEY_SET_VALUE) as handle:
                winreg.DeleteValue(handle, prog)
        except OSError:
            pass
        try:                                          # 惟删本器所书之默认值
            with winreg.OpenKey(root, CLASSES + ext, 0, winreg.KEY_READ | winreg.KEY_SET_VALUE) as handle:
                if winreg.QueryValueEx(handle, '')[0] == prog:
                    winreg.DeleteValue(handle, '')
        except OSError:
            pass
    notify_shell()


# ==================== 编辑窗口 ====================
class App:
    def __init__(self, root, file=None):
        self.root = root
        self.cfg = load_config()
        self.scale = max(1.0, root.winfo_fpixels('1i') / 96)
        self.advanced = tk.BooleanVar(root, value=self.cfg['advanced'])
        self.mono, self.small, self.bold = tkfont.Font(root), tkfont.Font(root), tkfont.Font(root)
        self.ui_font = tkfont.nametofont('TkDefaultFont').copy()
        self.ui_font.configure(size=11)
        self.vm = self.program = self.binary = self.console = None
        self.running = self.stepping = False
        self.timer = self.paint_timer = self.autosave_timer = None
        self.queue = ''
        self.out_buffer = []
        self.bad_line = 0
        self.path = None
        self.name = '未名'
        self.saved_text = ''
        self.dialogs = {}

        root.minsize(self.px(460), self.px(340))
        root.geometry(self.size_text(860, 640))
        self.apply_fonts()
        self.build_menu()
        self.build_editor()
        self.bind_keys()
        self.apply_settings(save=False)
        root.protocol('WM_DELETE_WINDOW', self.quit)

        # 双击文件而启者，先启其文件；否则续开前卷
        last = self.cfg['path']
        if file:
            opened = self.open_path(os.path.abspath(file))
        else:
            opened = self.cfg['restore_last'] and last and os.path.isfile(last) and self.open_path(last)
        if not opened:
            self.set_source(EXAMPLES['问安'], '问安')

    def px(self, n):
        return int(n * self.scale)

    def size_text(self, w, h):
        return (f'{min(self.px(w), self.root.winfo_screenwidth() - 40)}x'
                f'{min(self.px(h), self.root.winfo_screenheight() - 80)}')

    # ---------- 菜单与构件 ----------
    def settings_menu(self, parent):
        settings = tk.Menu(parent, tearoff=0)
        settings.add_command(label='诸项设置…', command=self.open_settings, accelerator='控＋逗号')
        advanced = tk.Menu(settings, tearoff=0)
        advanced.add_checkbutton(label='显示汇编详情', variable=self.advanced, command=self.toggle_detail)
        advanced.add_separator()
        advanced.add_command(label='结缘文件（双击即启）', command=lambda: self.set_association(True))
        advanced.add_command(label='解除文件之缘', command=lambda: self.set_association(False))
        settings.add_cascade(label='高级', menu=advanced)
        return settings

    def set_association(self, link):
        if sys.platform != 'win32':
            messagebox.showinfo('文件结缘', '此事惟视窗系统可行。', parent=self.root)
            return
        try:
            associate_files() if link else unassociate_files()
        except OSError as e:
            messagebox.showerror('文件结缘', f'事未成：{system_reason(e)}', parent=self.root)
            return
        text = ('缘已结。此后双击 .牍、.简 之卷，即以本器启之。\n'
                '若系统仍问以何器启之，请择本器并勾选“始终”。\n'
                '本器若移易位置，须重结一次。') if link else '缘已解。'
        messagebox.showinfo('文件结缘', text, parent=self.root)

    def build_menu(self):
        menubar = tk.Menu(self.root)

        def menu(label, items):
            m = tk.Menu(menubar, tearoff=0)
            self.add_items(m, items)
            menubar.add_cascade(label=label, menu=m)
            return m

        files = menu('卷帙', [('开新篇', self.new, '控＋恩'), ('启旧卷', self.open, '控＋欧')])
        self.recent_menu = tk.Menu(files, tearoff=0)
        files.add_cascade(label='近阅之卷', menu=self.recent_menu)
        self.add_items(files, [('藏卷（.牍）', self.save, '控＋艾斯'), ('别藏一卷', self.save_as, '控＋档＋艾斯'),
                               ('铸简（.简）', self.export), None, ('辞去', self.quit)])
        menu('施行', [('通篇施行', self.run, '功能五'), ('逐句徐行', self.step, '功能十'), ('中道而止', self.stop, '退出键'),
                     ('勘校全篇', self.check)])
        menu('修订', self.edit_items() + [None, ('拂拭回音', self.wipe)])
        menu('范文', [(k, lambda k=k: self.example(k)) for k in EXAMPLES])
        menubar.add_cascade(label='设置', menu=self.settings_menu(menubar))
        menu('典籍', [('凡例', lambda: self.dialog(HelpDialog), '功能一'), ('关于', lambda: self.dialog(AboutDialog))])
        self.root.config(menu=menubar)

    def add_items(self, menu, items):
        for item in items:
            if item is None:
                menu.add_separator()
            else:
                menu.add_command(label=item[0], command=item[1], accelerator=item[2] if len(item) > 2 else '')

    def edit_items(self):
        send = lambda e: lambda: self.src.event_generate(e)
        return [('撤前笔', send('<<Undo>>'), '控＋贼德'), ('复前笔', send('<<Redo>>'), '控＋歪'), None,
                ('剪裁', send('<<Cut>>'), '控＋艾克斯'), ('抄录', send('<<Copy>>'), '控＋西'),
                ('粘附', send('<<Paste>>'), '控＋维'), ('削除', self.delete_selection, '删除键'),
                ('全选', self.select_all, '控＋诶'), None,
                ('寻与易…', lambda: self.dialog(FindDialog), '控＋艾弗'), ('往某行…', lambda: self.dialog(GotoDialog), '控＋吉'),
                ('批注／去批注', self.toggle_comment, '控＋丘'), ('增缩进', self.indent, '制表'),
                ('减缩进', self.unindent, '档＋制表'), ('化为全角', self.full_width)]

    def build_editor(self):
        self.symbol_bar = SymbolBar(self.root, self)
        self.status = tk.Label(self.root, anchor='e', padx=8)
        self.body = tk.Frame(self.root)
        self.body.pack(fill='both', expand=True)
        self.body.grid_rowconfigure(0, weight=1)
        self.body.grid_columnconfigure(1, weight=1)
        self.gutter = tk.Canvas(self.body, width=self.px(48), height=10, highlightthickness=0, cursor='arrow')
        self.anchor_line = 1
        self.gutter.bind('<Button-1>', self.gutter_press)
        self.gutter.bind('<Shift-Button-1>', self.gutter_drag)
        self.gutter.bind('<B1-Motion>', self.gutter_drag)
        self.gutter.bind('<MouseWheel>', lambda e: self.src.yview_scroll(-1 if e.delta > 0 else 1, 'units'))
        self.gutter.bind('<Button-4>', lambda e: self.src.yview_scroll(-1, 'units'))
        self.gutter.bind('<Button-5>', lambda e: self.src.yview_scroll(1, 'units'))
        self.gutter.grid(row=0, column=0, sticky='ns')
        self.src = tk.Text(self.body, font=self.mono, undo=True, relief='flat', padx=6, pady=4, width=10, height=3)
        self.src.grid(row=0, column=1, sticky='nsew')
        yscroll = ttk.Scrollbar(self.body, command=self.src.yview)
        yscroll.grid(row=0, column=2, sticky='ns')
        self.xscroll = ttk.Scrollbar(self.body, orient='horizontal', command=self.src.xview)
        self.xscroll.grid(row=1, column=1, sticky='ew')

        def scrolled(first, last):
            yscroll.set(first, last)
            self.draw_gutter()

        self.src.configure(yscrollcommand=scrolled, xscrollcommand=self.xscroll.set)
        self.src.bind('<<Modified>>', self.on_modified)
        self.src.bind('<Configure>', lambda e: self.draw_gutter())
        for event in ('<KeyRelease>', '<ButtonRelease-1>'):
            self.src.bind(event, lambda e: self.cursor_moved(), add='+')
        self.src.bind('<Return>', self.on_return)
        self.src.bind('<Tab>', lambda e: (self.indent(), 'break')[1])
        for event in ('<Shift-Tab>', '<ISO_Left_Tab>'):
            try:
                self.src.bind(event, lambda e: (self.unindent(), 'break')[1])
            except tk.TclError:
                pass
        self.src.bind('<KeyPress>', self.on_key)
        self.src.bind('<Control-MouseWheel>', lambda e: (self.zoom(1 if e.delta > 0 else -1), 'break')[1])
        self.src.bind('<Control-Button-4>', lambda e: (self.zoom(1), 'break')[1])
        self.src.bind('<Control-Button-5>', lambda e: (self.zoom(-1), 'break')[1])
        self.context = tk.Menu(self.root, tearoff=0)
        self.add_items(self.context, self.edit_items() + [None, ('通篇施行', self.run, '功能五'),
                                                          ('逐句徐行', self.step, '功能十'), ('勘校全篇', self.check)])
        bind_context(self.src, self.show_context)

    def line_at(self, y):
        return int(self.src.index(f'@0,{y}').split('.')[0])

    def select_lines(self, first, last):
        low, high = sorted((first, last))
        self.src.tag_remove('sel', '1.0', 'end')
        self.src.tag_add('sel', f'{low}.0', f'{high + 1}.0')
        self.src.mark_set('insert', f'{last}.0' if last < first else f'{last}.end')
        self.src.see('insert')
        self.src.focus_set()
        self.cursor_moved()

    def gutter_press(self, event):
        self.anchor_line = self.line_at(event.y)
        self.select_lines(self.anchor_line, self.anchor_line)

    def gutter_drag(self, event):
        self.select_lines(self.anchor_line, self.line_at(event.y))

    def show_context(self, event):
        self.src.focus_set()
        if event.num in (1, 2, 3):
            index = self.src.index(f'@{event.x},{event.y}')
            inside = (self.src.tag_ranges('sel') and self.src.compare('sel.first', '<=', index)
                      and self.src.compare(index, '<', 'sel.last'))
            if not inside:
                self.src.tag_remove('sel', '1.0', 'end')
                self.src.mark_set('insert', index)
        popup(self.context, event)
        return 'break'

    def bind_run_keys(self, window):
        for key, action in (('<F5>', self.run), ('<Control-Return>', self.run), ('<F10>', self.step),
                            ('<Escape>', self.stop)):
            window.bind(key, lambda e, a=action: (a(), 'break')[1])

    def bind_keys(self):
        self.bind_run_keys(self.root)
        self.root.bind('<F1>', lambda e: self.dialog(HelpDialog))
        keys = (('<Control-Return>', self.run), ('<Control-o>', self.open), ('<Control-n>', self.new),
                ('<Control-s>', self.save), ('<Control-S>', self.save_as), ('<Control-a>', self.select_all),
                ('<Control-f>', lambda: self.dialog(FindDialog)), ('<Control-g>', lambda: self.dialog(GotoDialog)),
                ('<Control-q>', self.toggle_comment), ('<Control-comma>', self.open_settings),
                ('<Control-y>', lambda: self.src.event_generate('<<Redo>>')),
                ('<Control-equal>', lambda: self.zoom(1)), ('<Control-plus>', lambda: self.zoom(1)),
                ('<Control-minus>', lambda: self.zoom(-1)), ('<Control-0>', lambda: self.zoom(0)))
        for key, action in keys:      # 绑于编辑区，以免其默认行为插入字符
            self.src.bind(key, lambda e, a=action: (a(), 'break')[1])

    def dialog(self, cls, *args):
        old = self.dialogs.get(cls)
        if old is not None and old.winfo_exists():
            old.deiconify()
            old.lift()
            old.focus_set()
            return old
        self.dialogs[cls] = cls(self, *args)
        return self.dialogs[cls]

    def open_settings(self, page=0):
        d = self.dialog(SettingsDialog, page)
        d.book.select(page)

    # ---------- 设置之施用 ----------
    def apply_fonts(self):
        have = set(tkfont.families(self.root))
        family = self.cfg['font'] if self.cfg['font'] in have else next(
            (f for f in FONT_CHOICES if f in have), tkfont.nametofont('TkFixedFont').actual('family'))
        size = self.cfg['size']
        self.mono.configure(family=family, size=size)
        self.small.configure(family=family, size=max(8, min(size, 14) - 2))
        self.bold.configure(family=family, size=size, weight='bold')

    def apply_settings(self, save=True):
        cfg = self.cfg
        c = THEMES[cfg['theme']]
        self.advanced.set(cfg['advanced'])
        self.apply_fonts()
        src = self.src
        src.configure(background=c['bg'], foreground=c['fg'], insertbackground=c['fg'], selectbackground=c['sel'],
                      wrap='char' if cfg['wrap'] else 'none')
        self.gutter.configure(background=c['side'])
        src.tag_configure('line', background=c['line'])
        src.tag_configure('op', foreground=c['op'], font=self.bold)
        src.tag_configure('reg', foreground=c['reg'])
        src.tag_configure('str', foreground=c['str'])
        src.tag_configure('comment', foreground=c['com'])
        src.tag_configure('label', foreground=c['lab'], font=self.bold)
        src.tag_configure('expr', foreground=c['expr'])
        src.tag_configure('cur', background=c['cur'])
        src.tag_configure('bad', background=c['bad'])
        src.tag_raise('sel')
        self.gutter.grid() if cfg['line_numbers'] else self.gutter.grid_remove()
        self.xscroll.grid_remove() if cfg['wrap'] else self.xscroll.grid()
        # 顶栏与底栏须先于正文区布置，窗小时方不被挤去
        self.symbol_bar.pack_forget()
        self.status.pack_forget()
        if cfg['symbol_bar']:
            self.symbol_bar.pack(side='top', fill='x', before=self.body)
            self.symbol_bar.fill(cfg['symbols'].split())
        if cfg['status_bar']:
            self.status.pack(side='bottom', fill='x', before=self.body)
        if self.console:
            self.console.apply_settings()
            self.console.show_detail()
            self.console.refresh()
        elif cfg['advanced'] and save:
            self.get_console()
        self.paint()
        self.update_recent()
        self.schedule_autosave()
        if save:
            self.save_config()

    def save_config(self):
        self.cfg['path'] = self.path or ''
        try:
            with open(CONFIG, 'w', encoding='utf-8') as f:
                json.dump(self.cfg, f, ensure_ascii=False, indent=1)
        except OSError:
            pass

    def toggle_detail(self):
        self.cfg['advanced'] = self.advanced.get()
        self.save_config()
        if self.advanced.get():
            self.get_console()
        if self.console:
            self.console.show_detail()
            self.console.refresh()

    def zoom(self, step):
        self.cfg['size'] = min(max(self.cfg['size'] + step, 8), 36) if step else DEFAULTS['size']
        self.apply_fonts()
        self.symbol_bar.fill(self.cfg['symbols'].split())
        self.root.after_idle(self.draw_gutter)
        self.update_status()
        self.save_config()

    def schedule_autosave(self):
        if self.autosave_timer:
            self.root.after_cancel(self.autosave_timer)
        self.autosave_timer = None
        if self.cfg['autosave'] > 0:
            self.autosave_timer = self.root.after(self.cfg['autosave'] * 60000, self.autosave)

    def autosave(self):
        if self.path and self.dirty():
            self.save()
        self.schedule_autosave()

    # ---------- 编辑 ----------
    def source(self):
        return self.src.get('1.0', 'end-1c')

    def dirty(self):
        return not self.binary and self.source() != self.saved_text

    def update_title(self):
        self.root.title(f'{"*" if self.dirty() else ""}《{self.name}》 - 牍言')

    def update_status(self):
        line, col = self.src.index('insert').split('.')
        self.status.config(text=f'行{to_han(int(line))}　列{to_han(int(col) + 1)}　字号{to_han(self.cfg["size"])}')

    def cursor_moved(self):
        self.update_status()
        self.src.tag_remove('line', '1.0', 'end')
        if self.cfg['current_line']:
            self.src.tag_add('line', 'insert linestart', 'insert lineend+1c')

    def selected_lines(self):
        if self.src.tag_ranges('sel'):
            first, last = self.src.index('sel.first'), self.src.index('sel.last')
            end = int(last.split('.')[0]) - (last.endswith('.0') and first != last)
        else:
            first = last = self.src.index('insert')
            end = int(last.split('.')[0])
        return range(int(first.split('.')[0]), end + 1)

    def edit_lines(self, change):
        if self.binary:
            return
        lines = self.selected_lines()
        self.src.edit_separator()
        self.src.configure(autoseparators=False)
        for n in lines:
            old = self.src.get(f'{n}.0', f'{n}.end')
            new = change(old)
            if new != old:
                self.src.delete(f'{n}.0', f'{n}.end')
                self.src.insert(f'{n}.0', new)
        self.src.configure(autoseparators=True)
        self.src.edit_separator()
        if len(lines) > 1:
            self.src.tag_add('sel', f'{lines[0]}.0', f'{lines[-1]}.end')

    def indent(self):
        pad = '　' * self.cfg['indent']
        if self.src.tag_ranges('sel'):
            self.edit_lines(lambda s: pad + s)
        elif not self.binary:
            self.src.insert('insert', pad)

    def unindent(self):
        self.edit_lines(lambda s: s[len(re.match(r'[ \t　]{0,%d}' % self.cfg['indent'], s).group()):])

    def toggle_comment(self):
        lines = [self.src.get(f'{n}.0', f'{n}.end') for n in self.selected_lines()]
        if all(s.lstrip().startswith('※') for s in lines if s.strip()):
            self.edit_lines(lambda s: re.sub('^(\\s*)※　?', r'\1', s))
        else:
            self.edit_lines(lambda s: '※　' + s if s.strip() else s)

    def on_return(self, event):
        if event.state & 0x4 or self.binary or not self.cfg['auto_indent']:
            return None
        before = self.src.get('insert linestart', 'insert')
        pad = re.match(r'[ \t　]*', before).group()
        if not pad and strip_comment(before).rstrip().endswith('：'):
            pad = '　' * self.cfg['indent']
        if self.src.tag_ranges('sel'):
            self.src.delete('sel.first', 'sel.last')
        self.src.insert('insert', '\n' + pad)
        self.src.see('insert')
        return 'break'

    def in_text(self):
        """光标是否在引文或批注之中"""
        close = None
        for ch in self.src.get('insert linestart', 'insert'):
            if close:
                close = None if ch == close else close
            elif ch == '※':
                return True
            else:
                close = QUOTES.get(ch)
        return close is not None

    def on_key(self, event):
        ch = event.char
        if self.binary or not ch or event.state & 0x4:
            return None
        if ch in '”’」』】）' and self.cfg['auto_pair'] and self.src.get('insert') == ch:
            self.src.mark_set('insert', 'insert+1c')
            return 'break'
        converted = ch
        if self.cfg['auto_full'] and ch in HALF_MAP and not self.in_text():
            converted = HALF_MAP[ch]
        if self.cfg['auto_pair'] and converted in AUTO_PAIRS:
            close = AUTO_PAIRS[converted]
            if self.src.tag_ranges('sel'):
                inner = self.src.get('sel.first', 'sel.last')
                self.src.delete('sel.first', 'sel.last')
            else:
                inner = ''
            self.src.insert('insert', converted + inner + close)
            self.src.mark_set('insert', 'insert-1c')
            return 'break'
        if converted != ch:
            self.insert_symbol(converted)
            return 'break'
        return None

    def insert_symbol(self, s):
        if self.binary:
            return
        text = '　' if s == '空' else s
        if self.src.tag_ranges('sel'):
            self.src.delete('sel.first', 'sel.last')
        self.src.insert('insert', text)
        if len(s) == 2 and AUTO_PAIRS.get(s[0]) == s[1]:
            self.src.mark_set('insert', 'insert-1c')
        self.src.focus_set()

    def delete_selection(self):
        if not self.binary and self.src.tag_ranges('sel'):
            self.src.delete('sel.first', 'sel.last')

    def select_all(self):
        self.src.tag_add('sel', '1.0', 'end-1c')

    def replace_all(self, new):
        self.src.edit_separator()
        self.src.configure(autoseparators=False)
        self.src.delete('1.0', 'end')
        self.src.insert('1.0', new)
        self.src.configure(autoseparators=True)
        self.src.edit_separator()

    def full_width(self):
        if not self.binary:
            new = to_full_width(self.source())
            if new != self.source():
                self.replace_all(new)

    def on_modified(self, event=None):
        if not self.src.edit_modified():
            return
        self.src.edit_modified(False)
        if self.vm and not self.vm.done:
            self.halt()
            self.log('\n（原稿既改，施行遂止）\n', 'info')
        else:
            self.halt()
        self.bad_line = 0
        self.program = None
        self.update_title()
        if self.paint_timer:
            self.root.after_cancel(self.paint_timer)
        self.paint_timer = self.root.after(80, self.paint)
        self.refresh_console()

    def paint(self):
        self.paint_timer = None
        src = self.src
        for tag in ('op', 'reg', 'str', 'comment', 'label', 'expr', 'bad'):
            src.tag_remove(tag, '1.0', 'end')
        if self.cfg['highlight']:
            for n, line in enumerate(self.source().split('\n'), 1):
                parts, col, depth = TOKEN_RE.split(line), 0, 0
                for i, t in enumerate(parts):
                    tag = None
                    if t.startswith('※'):
                        tag = 'comment'
                    elif t[:1] and t[0] in '「『“‘':
                        tag = 'str'
                    elif depth > 0 and EXPR_WORDS.search(t) and t.strip('＋－'):
                        for m in EXPR_WORDS.finditer(t):
                            src.tag_add('expr', f'{n}.{col + m.start()}', f'{n}.{col + m.end()}')
                    elif t in OPS or t in ('藏', '定'):
                        tag = 'op'
                    elif len(t) == 1 and t in REGS:
                        tag = 'reg'
                    elif t and i + 1 < len(parts) and parts[i + 1].startswith('：'):
                        tag = 'label'
                    if tag:
                        src.tag_add(tag, f'{n}.{col}', f'{n}.{col + len(t)}')
                    if tag not in ('str', 'comment'):
                        depth += sum(t.count(c) for c in '【（') - sum(t.count(c) for c in '】）')
                    col += len(t)
        self.mark_current()
        if self.bad_line and not self.binary:
            src.tag_add('bad', f'{self.bad_line}.0', f'{self.bad_line + 1}.0')
            src.see(f'{self.bad_line}.0')
        self.cursor_moved()
        self.draw_gutter()

    def mark_current(self):
        self.src.tag_remove('cur', '1.0', 'end')
        vm = self.vm
        if vm and not vm.done and not self.binary and (not self.running or self.cfg['speed']):
            line = vm.code[vm.pc]['line']
            self.src.tag_add('cur', f'{line}.0', f'{line + 1}.0')
            self.src.see(f'{line}.0')

    def draw_gutter(self):
        self.gutter.delete('all')
        if not self.cfg['line_numbers']:
            return
        total = int(self.src.index('end-1c').split('.')[0])
        longest = max(len(to_han(i)) for i in range(1, min(total, 9999) + 1))
        width = max(self.px(40), self.small.measure('国' * longest) + 16)
        if int(self.gutter.cget('width')) != width:
            self.gutter.configure(width=width)
        color = THEMES[self.cfg['theme']]['dim']
        index = self.src.index('@0,0 linestart')
        while True:
            info = self.src.dlineinfo(index)
            if info is not None:
                self.gutter.create_text(width - 6, info[1], anchor='ne', text=to_han(int(index.split('.')[0])),
                                        fill=color, font=self.small)
            following = self.src.index(f'{index}+1line linestart')
            if following == index or self.src.compare(following, '>', f'@0,{self.src.winfo_height()}'):
                break
            if following.split('.')[0] == index.split('.')[0]:
                break
            index = following

    # ---------- 卷帙 ----------
    def set_source(self, text, name, path=None, binary=None):
        self.halt()
        self.binary, self.path, self.name = binary, path, name
        self.program, self.bad_line = binary, 0
        self.src.configure(state='normal')
        self.src.delete('1.0', 'end')
        self.src.insert('1.0', text)
        self.src.edit_reset()
        self.src.edit_modified(False)
        self.saved_text = self.source()
        self.src.mark_set('insert', '1.0')
        if binary:
            self.src.configure(state='disabled')
        if self.console:
            self.console.clear()
        self.paint()
        self.update_title()
        self.refresh_console()

    def may_discard(self):
        if not self.dirty():
            return True
        answer = messagebox.askyesnocancel('牍言', f'《{self.name}》尚未藏，藏之乎？', parent=self.root)
        if answer is None:
            return False
        return self.save() if answer else True

    def new(self):
        if self.may_discard():
            self.set_source('', '未名')

    def example(self, key):
        if self.may_discard():
            self.set_source(EXAMPLES[key], key)

    def open(self):
        if not self.may_discard():
            return
        path = filedialog.askopenfilename(parent=self.root, title='启旧卷',
                                          filetypes=[('牍言之卷', '*.牍 *.简'), ('诸卷', '*')])
        if path:
            self.open_path(path)

    def open_recent(self, path):
        if self.may_discard():
            self.open_path(path)

    def remember(self, path):
        path = os.path.abspath(path)
        self.cfg['recent'] = ([path] + [p for p in self.cfg['recent'] if p != path])[:8]
        self.update_recent()

    def update_recent(self):
        self.recent_menu.delete(0, 'end')
        for p in self.cfg['recent']:
            self.recent_menu.add_command(label=str(p), command=lambda p=p: self.open_recent(p))
        if not self.cfg['recent']:
            self.recent_menu.add_command(label='（尚无）', state='disabled')

    def clear_recent(self):
        self.cfg['recent'] = []
        self.update_recent()
        self.save_config()

    def open_path(self, path):
        name, ext = os.path.splitext(os.path.basename(path))
        try:
            with open(path, encoding='utf-8-sig') as f:
                text = f.read()
            binary = load_binary(text) if ext == '.简' else None
        except OSError as e:
            messagebox.showerror('牍言', f'此卷不可启：{system_reason(e)}', parent=self.root)
            return False
        except Exception:
            messagebox.showerror('牍言', '此卷残阙，或体例不合。', parent=self.root)
            return False
        if binary:
            self.set_source('※ 此简已启。请按功能五通篇施行。', name, path, binary)
        else:
            self.set_source(text, name, path)
        self.remember(path)
        return True

    def write_file(self, path, text, backup=False):
        try:
            if backup and os.path.isfile(path):
                with open(path, 'rb') as old, open(path + '.bak', 'wb') as copy:
                    copy.write(old.read())
            with open(path, 'w', encoding='utf-8', newline='\n') as f:
                f.write(text)
            return True
        except OSError as e:
            messagebox.showerror('牍言', f'藏卷未成：{system_reason(e)}', parent=self.root)
            return False

    def save(self):
        if self.binary:
            messagebox.showinfo('牍言', '简乃铸成之物，无原文可藏。', parent=self.root)
            return False
        if not self.path:
            return self.save_as()
        if not self.write_file(self.path, self.source(), self.cfg['backup']):
            return False
        self.saved_text = self.source()
        self.remember(self.path)
        self.update_title()
        return True

    def save_as(self):
        if self.binary:
            return self.save()
        path = filedialog.asksaveasfilename(parent=self.root, title='藏卷', initialfile=self.name + '.牍',
                                            defaultextension='.牍', filetypes=[('牍言原稿', '*.牍')])
        if not path:
            return False
        self.path = path
        self.name = os.path.splitext(os.path.basename(path))[0]
        return self.save()

    def export(self):
        prog = self.check(quiet=True)
        if not prog:
            return
        path = filedialog.asksaveasfilename(parent=self.root, title='铸简', initialfile=self.name + '.简',
                                            defaultextension='.简', filetypes=[('牍言之简', '*.简')])
        if path:
            data = {'magic': '牍言', 'ver': 3, 'code': prog['code'], 'data': prog['data']}
            if self.write_file(path, json.dumps(data, ensure_ascii=False)):
                self.log(f'简已铸成：{os.path.basename(path)}\n', 'info')

    def quit(self):
        if not self.may_discard():
            return
        self.halt()
        self.save_config()
        self.root.destroy()

    # ---------- 运行窗口 ----------
    def get_console(self, show=True):
        if self.console is None:
            self.console = Console(self)
        if show:
            self.console.deiconify()
            self.console.lift()
        return self.console

    def focus_editor(self):
        self.root.deiconify()
        self.root.lift()
        self.src.focus_force()

    def refresh_console(self):
        if self.console:
            self.console.refresh()

    def flush(self):
        if self.out_buffer:
            text = ''.join(self.out_buffer)
            self.out_buffer.clear()
            self.get_console(show=False).write(text)

    def log(self, text, tag=''):
        self.flush()
        self.get_console(show=False).write(text, tag)

    def wipe(self):
        if self.console:
            self.console.clear()

    def write(self, s):
        self.out_buffer.append(s)

    def clear(self):
        self.out_buffer.clear()
        self.get_console(show=False).clear()

    def read_line(self):
        if '\n' not in self.queue:
            return None
        line, self.queue = self.queue.split('\n', 1)
        return line

    def read_char(self):
        if not self.queue:
            return None
        c, self.queue = self.queue[0], self.queue[1:]
        return ord(c)

    # ---------- 勘校与施行 ----------
    def halt(self):
        if self.timer:
            self.root.after_cancel(self.timer)
        self.timer = None
        self.running = False
        self.vm = None
        self.queue = ''
        self.out_buffer.clear()
        if self.console:
            self.console.waiting = False

    def build(self):
        prog = self.binary or compile_source(self.source())
        errors = prog['errors']
        self.program = None if errors else prog
        self.bad_line = errors[0]['line'] if errors else 0
        if errors:
            console = self.get_console()
            console.clear()
            for e in errors:
                self.log(f"第{to_han(e['line'])}行：{e['msg']}\n", 'error')
        self.paint()
        if errors and not self.binary:
            for e in errors:
                self.src.tag_add('bad', f"{e['line']}.0", f"{e['line'] + 1}.0")
        self.refresh_console()
        return self.program

    def check(self, quiet=False):
        self.halt()
        prog = self.build()
        if prog and not quiet:
            self.get_console().clear()
            self.log(f"勘校无讹：凡{to_han(len(prog['code']))}令，藏数{to_han(len(prog['data']))}格。\n", 'info')
        return prog

    def load(self):
        self.halt()
        if self.cfg['save_before_run'] and self.path and self.dirty():
            self.save()
        prog = self.build()
        if not prog:
            return False
        console = self.get_console()
        if self.cfg['clear_before_run']:
            console.clear()
        self.vm = VM(prog, self)
        console.refresh()
        return True

    def run(self):
        if self.running:
            return
        if not self.vm or self.vm.done:
            if not self.load():
                return
        if self.console.waiting:
            self.console.ask()
            return
        self.console.deiconify()
        self.console.lift()
        self.console.out.focus_set()
        self.stepping, self.running = False, True
        self.paint()
        self.advance()

    def step(self):
        if not self.vm or self.vm.done:
            if self.load():
                self.stepping = True
                self.paint()
            return
        if self.console.waiting:
            self.console.ask()
            return
        if self.timer:
            self.root.after_cancel(self.timer)
            self.timer = None
        self.stepping, self.running = True, False
        self.advance()

    def stop(self):
        if self.vm and not self.vm.done:
            self.flush()
            self.halt()
            self.log('\n（中道而止）\n', 'info')
        else:
            self.halt()
        self.paint()
        self.refresh_console()

    def answer(self, line):
        if not self.vm or self.vm.done:
            return
        self.queue += line + '\n'
        if not self.stepping:
            self.running = True
        self.advance()

    def advance(self):
        vm, self.timer = self.vm, None
        if not vm:
            return
        speed, limit = self.cfg['speed'], self.cfg['step_limit']
        count = 1 if self.stepping or speed else 5000
        delay, result = speed or 1, 'ok'
        deadline = time.monotonic() + 0.05
        over = False
        try:
            for i in range(count):
                if limit and vm.steps >= limit and not vm.done:
                    over = True
                    break
                result = vm.step()
                if result in ('wait', 'done') or (result == 'sleep' and self.running):
                    break
                if i % 200 == 199 and time.monotonic() > deadline:
                    break
            self.flush()
        except Exception as e:
            self.flush()
            self.bad_line = vm.code[vm.pc]['line']
            vm.done = True
            self.running = False
            reason = e if isinstance(e, VMError) else '器内生变'
            self.log(f"\n行至第{to_han(self.bad_line)}行而踬：{reason}\n", 'error')
        if self.vm is not vm:
            return
        if over:
            vm.done = True
            self.log(f'\n已逾{to_han(limit)}步之限，施行遂止。\n', 'error')
        if result == 'done' or vm.done:
            self.running = False
            if result == 'done' and self.cfg['finish_note']:
                self.log(f'\n—— 事毕，凡行{to_han(vm.steps)}步 ——\n', 'info')
        elif result == 'wait':
            self.running = False
            self.console.ask()
        elif result == 'sleep':
            delay = max(vm.delay, 1)
        if self.running:
            if speed:
                self.mark_current()
            self.timer = self.root.after(delay, self.advance)
        else:
            self.paint()
        self.refresh_console()


def main():
    try:        # Windows 高分屏免模糊
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    root = tk.Tk()
    App(root, sys.argv[1] if len(sys.argv) > 1 else None)
    root.mainloop()


if __name__ == '__main__':
    main()
