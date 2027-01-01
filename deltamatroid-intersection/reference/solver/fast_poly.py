"""Arithmetic backend for the row-compression algorithm.

Only the square product in FieldMatrices.square is an exponent parameter.
It uses Strassen by default. Its implementation can be replaced by any field
matrix product. The surrounding algorithms use quasi-linear polynomial
convolution, degree grouping and a recursive column rank profile.
"""
from __future__ import annotations

from math import isqrt
from poly_kernel import (PolynomialMatrices, ONE, Z, ZERO, cols, constant,
                         poly, zeros)


def _join(a, b, c, d):
    return [x+y for x,y in zip(a,b)] + [x+y for x,y in zip(c,d)]


class FieldMatrices:
    """Linear algebra over the coefficient field, with optional injected MM."""

    def __init__(self, field, *, square_mm=None, cutoff=32):
        self.k = field
        self.square_mm = square_mm
        self.cutoff = max(1, cutoff)

    def add(self, a, b):
        if a is None:
            return b
        if b is None:
            return a
        plus = self.k.add
        return [[plus(x,y) for x,y in zip(u,v)] for u,v in zip(a,b)]

    def neg(self, a):
        if a is None:
            return None
        return [[self.k.neg(x) for x in row] for row in a]

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def scale(self, a, t):
        if a is None or t == 1:
            return a
        return [[self.k.mul(x,t) for x in row] for row in a]

    def _classical(self, a, b):
        c = [[0]*len(b[0]) for _ in a]
        plus, times = self.k.add, self.k.mul
        for i, row in enumerate(a):
            for t, x in enumerate(row):
                if x:
                    for j, y in enumerate(b[t]):
                        if y:
                            c[i][j] = plus(c[i][j], times(x, y))
        return c

    def square(self, a, b):
        """Both inputs have the same power-of-two order. Inputs are read-only."""
        if self.square_mm is not None:
            return self.square_mm(a,b)
        n = len(a)
        if n <= self.cutoff:
            return self._classical(a,b)
        cut = n//2
        def parts(u):
            return ([v[:cut] for v in u[:cut]], [v[cut:] for v in u[:cut]],
                    [v[:cut] for v in u[cut:]], [v[cut:] for v in u[cut:]])
        (a,b,c,d), (e,f,g,h) = parts(a), parts(b)
        add, sub, mul = self.add, self.sub, self.square
        m1 = mul(add(a,d), add(e,h))
        m2 = mul(add(c,d), e)
        m3 = mul(a, sub(f,h))
        m4 = mul(d, sub(g,e))
        m5 = mul(add(a,b), h)
        m6 = mul(sub(c,a), add(e,f))
        m7 = mul(sub(b,d), add(g,h))
        return _join(add(sub(add(m1,m4),m5),m7), add(m3,m5), add(m2,m4),
                     add(add(sub(m1,m2),m3),m6))

    def mm(self, a, b):
        if a is None or b is None:
            return None
        m, r, n = len(a), len(b), len(b[0])
        assert len(a[0]) == r
        if not n:
            return [[] for _ in a]
        if max(r,n) <= self.cutoff and self.square_mm is None:
            return self._classical(a,b)
        size = 1 << (max(r,n)-1).bit_length()
        def pad(u):
            return [row+[0]*(size-len(row)) for row in u] + [[0]*size]*(size-len(u))
        bb = pad(b)
        out = []
        for i in range(0,m,size):
            block = a[i:i+size]
            cc = self.square(pad(block), bb)
            out.extend(row[:n] for row in cc[:len(block)])
        return out

    def profile(self, a):
        """Pivot rows I, leftmost independent columns J and inverse of a[I,J]."""
        n = len(a[0])
        if n == 1:
            for i, row in enumerate(a):
                if row[0]:
                    return [i], [0], [[self.k.inv(row[0])]]
            return [], [], []
        h = n//2
        l, r = [row[:h] for row in a], [row[h:] for row in a]
        i, j, pinv = self.profile(l)
        if not j:
            t, u, inv = self.profile(r)
            return t, [x+h for x in u], inv
        if len(i) == len(a):
            return i, j, pinv
        basis = cols(l,j)
        coeff = self.mm(pinv, [r[k] for k in i])
        reduced = self.sub(r, self.mm(basis,coeff))
        t, u, sinv = self.profile(reduced)
        if not u:
            return i,j,pinv
        # Invert the selected minor by the Schur complement. Its (2,2) block
        # after elimination is reduced[t,u] and sinv is already available.
        q = cols(coeff, u)
        w = self.mm([basis[k] for k in t], pinv)
        y = self.mm(q, sinv)
        inv = _join(self.add(pinv, self.mm(y,w)), self.neg(y),
                    self.neg(self.mm(sinv,w)), sinv)
        return i+t, j+[x+h for x in u], inv


class Convolution:
    """Quasi-linear polynomial convolution with matrix coefficients.

    r=2 outside characteristic two, r=3 in characteristic two. In the auxiliary
    algebra, 1 + y^M + ... + y^((r-1) M) = 0 and y^(r M) = 1. An FFT butterfly
    thus needs only additions and shifts. None represents a zero matrix.
    """
    def __init__(self, arithmetic, cutoff=48):
        self.ar = arithmetic
        self.radix = 3 if arithmetic.k.p == 2 else 2
        self.cutoff = max(1,cutoff)

    def _reduce(self, v, m, offset=0):
        r, add = self.radix, self.ar.add
        a = [None]*(r*m)
        for i,x in enumerate(v):
            if x is not None:
                j = (i+offset) % (r*m)
                a[j] = add(a[j],x)
        low = (r-1)*m
        for j in range(m):
            if a[low+j] is not None:
                t = self.ar.neg(a[low+j])
                for i in range(j,low,m):
                    a[i] = add(a[i],t)
        return a[:low]

    def _fft(self, a, m, sign):
        r, n = self.radix, len(a)
        if n == 1:
            return a
        assert n % r == 0 and (r*m) % n == 0
        sub = [self._fft(a[i::r],m,sign) for i in range(r)]
        out = []
        for k in range(n):
            j = k % (n//r)
            v = sub[0][j]
            for i in range(1,r):
                w = self._reduce(sub[i][j], m, sign*i*k*(r*m//n))
                v = list(map(self.ar.add,v,w))
            out.append(v)
        return out

    def product(self, a, b):
        """Full convolution. The coefficient matrices may be rectangular."""
        d, r = max(len(a),len(b)), self.radix
        length = len(a)+len(b)-1
        block = isqrt(d-1)+1
        count = (d+block-1)//block
        n = m = 1
        while n < 2*count-1:
            n *= r
        while r*m < n or (r-1)*m < 2*block-1:
            m *= r
        width = (r-1)*m
        if d <= self.cutoff or width >= d:
            out = [None]*length
            for i,x in enumerate(a):
                if x is not None:
                    for j,y in enumerate(b):
                        if y is not None:
                            out[i+j] = self.ar.add(out[i+j],self.ar.mm(x,y))
            return out

        def pack(v):
            blocks = []
            for j in range(n):
                x = v[j*block:(j+1)*block]
                blocks.append(x+[None]*(width-len(x)))
            return self._fft(blocks,m,1)

        aa,bb = pack(a),pack(b)
        dd = [self._reduce(self.product(x,y),m) for x,y in zip(aa,bb)]
        cc = self._fft(dd,m,-1)
        order, scale = n, 1
        while order > 1:
            doubled = self.ar.k.add(scale,scale)
            scale = doubled if r == 2 else self.ar.k.add(doubled,scale)
            order //= r
        inv = self.ar.k.inv(scale)
        out = [None]*length
        for j,values in enumerate(cc):
            for i,x in enumerate(values):
                k = j*block+i
                if k < length and x is not None:
                    out[k] = self.ar.add(out[k],self.ar.scale(x,inv))
        return out


class FastPolynomialMatrices(PolynomialMatrices):
    """Parametric fast backend. All field products pass through FieldMatrices."""

    def __init__(self, field, check=False, *, square_mm=None, matrix_cutoff=32,
                 conv_cutoff=48, tiny=8):
        super().__init__(field,check)
        self.ar = FieldMatrices(field, square_mm=square_mm, cutoff=matrix_cutoff)
        self.conv = Convolution(self.ar,cutoff=conv_cutoff)
        self.tiny = max(0,tiny)

    def _step(self,a,s):
        n = len(s)
        if n <= self.tiny:
            return super()._step(a,s)
        table = [[f[0] if f else 0 for f in row] for row in a]
        order = sorted(range(n),key=s.__getitem__)
        ii,jj,inv = self.ar.profile(cols(table,order))
        pivots = [order[j] for j in jj]
        coordinates = self.ar.mm(inv,[table[i] for i in ii]) if ii else []
        chosen = set(pivots)
        p, d = zeros(n,n),list(s)
        for j in range(n):
            if j in chosen:
                p[j][j] = Z
                d[j] += 1
            else:
                p[j][j] = ONE
                for t,i in enumerate(pivots):
                    c = coordinates[t][j]
                    if c:
                        assert s[i] <= s[j]
                        p[i][j] = constant(self.k.neg(c))
        return p,d,chosen

    def mul(self,f,g):
        if not f or not g:
            return ZERO
        if max(len(f),len(g)) <= self.conv.cutoff:
            return super().mul(f,g)
        a = [[[x]] if x else None for x in f]
        b = [[[x]] if x else None for x in g]
        return poly(u[0][0] if u is not None else 0 for u in self.conv.product(a,b))

    @staticmethod
    def _coeffs(a):
        """Dense matrix polynomial to coefficient matrices, discarding zero levels."""
        d = max(len(f) for row in a for f in row)
        out = []
        for t in range(d):
            mat = [[f[t] if t < len(f) else 0 for f in row] for row in a]
            out.append(mat if any(any(row) for row in mat) else None)
        return out

    def mm(self,a,b):
        """Multiply by grouping inner indices. No common large degree padding."""
        rows, m, n = len(a),len(b),len(b[0])
        assert len(a[0]) == m
        if not n:
            return [[] for _ in a]
        s = [max(0,max(map(len,col))-1) for col in zip(*a)]
        t = [max((s[i]+len(f)-1 for i,f in enumerate(col) if f), default=0)
             for col in zip(*b)]
        if max(rows,m,n,max(t)+1,max(s)+1) <= self.tiny:
            return super().mm(a,b)
        D = m + sum(s) + sum(t)
        d = (D+m-1)//m
        out = [[[0]*(u+1) for u in t] for _ in range(rows)]
        groups = {}
        for i,degree in enumerate(s):
            # Merge the light group and the first dyadic group, both at h=d.
            h = d
            while 2*h <= degree:
                h *= 2
            groups.setdefault(h,[]).append(i)
        for h, jj in groups.items():
            left = self._coeffs(cols(a,jj))
            if not left:
                continue
            right = [[] for _ in jj]
            # Each entry in which identifies an output column and a power of z.
            which = []
            for j in range(n):
                top = max(len(b[i][j]) for i in jj)
                for pos in range(0,top,h):
                    which.append((j,pos))
                    for row,i in enumerate(jj):
                        right[row].append(poly(b[i][j][pos:pos+h]))
            if not which:
                continue
            if self.check:
                assert len(jj) <= 2*((D+h-1)//h)
                assert len(which) <= n + (D+h-1)//h
            product = self.conv.product(left,self._coeffs(right))
            for power,mat in enumerate(product):
                if mat is None:
                    continue
                for i,row in enumerate(mat):
                    for (j,pos),x in zip(which,row):
                        if x:
                            coeff = out[i][j]
                            coeff[pos+power] = self.k.add(coeff[pos+power],x)
        return [[poly(f) for f in row] for row in out]
