import LeanProofs.Spec
namespace C4

/-! # 復号器 (信頼不要)
solver/src/model.rs のモデルと、符号化に対応する復号の Lean 版。
検査器にとっては「次の列を返す関数」にすぎず、健全性には関係しない。 -/

/-! ## pack: 64 文字 → バイト列 -/

def b64val (b : UInt8) : Option Nat :=
  let x := b.toNat
  if 65 ≤ x ∧ x ≤ 90 then some (x - 65)
  else if 97 ≤ x ∧ x ≤ 122 then some (x - 71)
  else if 48 ≤ x ∧ x ≤ 57 then some (x + 4)
  else if x = 43 then some 62
  else if x = 47 then some 63
  else none

def unpack (s : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut acc : Nat := 0
  let mut n : Nat := 0
  for b in s do
    match b64val b with
    | none => pure ()
    | some v =>
      acc := acc * 64 + v
      n := n + 6
      if n ≥ 8 then
        n := n - 8
        out := out.push (acc >>> n).toUInt8
        acc := acc % (2 ^ n)
  return out

/-! ## 盤面のビット演算 (board.rs の winning_position の写し) -/

def botMask : UInt64 := 0x0000040810204081
def boardMask : UInt64 := botMask * 63

def dirWins (p s : UInt64) : UInt64 :=
  let q := (p <<< s) &&& (p <<< (2 * s))
  let r := (q &&& (p <<< (3 * s))) ||| (q &&& (p >>> s))
  let q := (p >>> s) &&& (p >>> (2 * s))
  r ||| (q &&& (p <<< s)) ||| (q &&& (p >>> (3 * s)))

def winningPosition (p mask : UInt64) : UInt64 :=
  let r := (p <<< 1) &&& (p <<< 2) &&& (p <<< 3)
  (r ||| dirWins p 7 ||| dirWins p 6 ||| dirWins p 8) &&& (boardMask ^^^ mask)

/-! ## 特徴 -/

def mix64 (a b : UInt64) : UInt64 :=
  let x := (a ^^^ ((b <<< 29) ||| (b >>> 35))) * 0x9E3779B97F4A7C15
  let x := x ^^^ (x >>> 31)
  let x := x * 0xBF58476D1CE4E5B9
  x ^^^ (x >>> 29)

/-- 列の石数。列の石は下から詰まっている。 -/
def colHeight (mask c : UInt64) : UInt64 :=
  let col := (mask >>> (7 * c)) &&& 63
  if col = 0 then 0 else if col = 1 then 1 else if col = 3 then 2
  else if col = 7 then 3 else if col = 15 then 4 else if col = 31 then 5 else 6

/-- 7 列の高さを 3 ビットずつ詰めたもの (列 c は 3c ビット目から)。 -/
def packHeights (mask : UInt64) : UInt64 :=
  (List.range 7).foldl (fun a c => a ||| (colHeight mask c.toUInt64 <<< (3 * c.toUInt64))) 0

@[inline] def hgt (hs c : UInt64) : UInt64 := (hs >>> (3 * c)) &&& 7

/-- マスの状態。x = 列 + 2, y = 段 + 2。0=空, 1=自分, 2=相手, 3=盤外 -/
@[inline] def cellAt (cur mask x y : UInt64) : UInt64 :=
  if x < 2 || x ≥ 9 || y < 2 || y ≥ 8 then 3
  else
    let b : UInt64 := 1 <<< ((x - 2) * 7 + (y - 2))
    if mask &&& b = 0 then 0 else if cur &&& b ≠ 0 then 1 else 2

def around (cur mask c r dist : UInt64) : UInt64 :=
  let x := c + 2
  let y := r + 2
  let a := cellAt cur mask (x - dist) (y - dist)
  let a := a * 4 + cellAt cur mask x (y - dist)
  let a := a * 4 + cellAt cur mask (x + dist) (y - dist)
  let a := a * 4 + cellAt cur mask (x - dist) y
  let a := a * 4 + cellAt cur mask (x + dist) y
  let a := a * 4 + cellAt cur mask (x - dist) (y + dist)
  let a := a * 4 + cellAt cur mask x (y + dist)
  a * 4 + cellAt cur mask (x + dist) (y + dist)

/-- 各列の着手可能マスから k 段上が x に含まれる列 (7 ビット)。 -/
def above (hs x k : UInt64) : UInt64 :=
  (List.range 7).foldl (fun a i =>
    let c := i.toUInt64
    let h := hgt hs c
    let row := h + k
    if h < 6 && row < 6 && (x >>> (c * 7 + row)) &&& 1 ≠ 0 then a ||| (1 <<< c) else a) 0

/-- 各列の、次に置くマス以上で最下の x の段: 0=なし, 1=偶数段, 2=奇数段 -/
def low (hs x : UInt64) : UInt64 :=
  (List.range 7).foldl (fun a i =>
    let c := i.toUInt64
    let h := hgt hs c
    let r := ((x >>> (c * 7 + h)) <<< h) &&& 63
    let t : UInt64 :=
      if r = 0 then 0 else if (r &&& (0 - r)) &&& 0x2A ≠ 0 then 2 else 1
    a * 3 + t) 0

/-! ## 整数の表 -/

def squashT : Array UInt32 :=
  #[1, 2, 3, 6, 10, 16, 27, 45, 73, 120, 194, 310, 488, 747, 1101, 1546, 2047, 2549, 2994,
    3348, 3607, 3785, 3901, 3975, 4022, 4050, 4068, 4079, 4085, 4089, 4092, 4093, 4094]

/-- squash。引数は logit + 2048。 -/
def squashOff (u : Nat) : UInt32 :=
  if u > 4095 then 4095
  else if u < 1 then 0
  else
    let w : UInt32 := (u % 128).toUInt32
    let i := u / 128
    (squashT.getD i 0 * (128 - w) + squashT.getD (i + 1) 0 * w + 64) >>> 7

/-- stretch。値は logit + 2048。 -/
def stretchTab : Array UInt32 := Id.run do
  let mut t : Array UInt32 := Array.replicate 4096 4095
  let mut pi : Nat := 0
  for i in [0:4095] do
    let v := (squashOff (i + 1)).toNat
    for _ in [0:4096] do
      if pi ≤ v then
        t := t.set! pi (i + 1).toUInt32
        pi := pi + 1
      else break
  return t

/-- 2^(i/256) (Q30) -/
def expTab : Array UInt64 := Id.run do
  let mut t : Array UInt64 := #[1073741824]
  for i in [1:256] do
    t := t.push ((t.getD (i - 1) 0 * 4306612134) >>> 32)
  return t

def apmInit : Array UInt32 := Id.run do
  let mut t : Array UInt32 := Array.mkEmpty 3696
  for _ in [0:112] do
    for i in [0:33] do
      t := t.push (squashOff (i * 128) * 16)
  return t

/-! ## モデル -/

structure BDec where
  buf   : ByteArray
  pos   : Nat
  range : UInt32
  code  : UInt32
  /-- 12 個の特徴 × 2^22。上位 22 ビットが確率、下位 10 ビットが回数。 -/
  tab   : Array UInt32
  /-- 64 組 × 25。i32 の 2 の補数。 -/
  w     : Array UInt32
  apm   : Array UInt32
  /-- 更新した判断の数 -/
  n     : UInt32

def getByte (buf : ByteArray) (i : Nat) : UInt32 :=
  if h : i < buf.size then buf[i].toUInt32 else 0

-- 大きい配列を閉じた項として持たせない (持つと最初の更新で複製される)
set_option compiler.extract_closed false in
def BDec.init (buf : ByteArray) : BDec :=
  { buf, pos := 4, range := 0xFFFFFFFF,
    code := (getByte buf 0 <<< 24) ||| (getByte buf 1 <<< 16) |||
            (getByte buf 2 <<< 8) ||| getByte buf 3,
    tab := Array.replicate 50331648 2147483648,
    w := Array.replicate 1600 16384,
    apm := apmInit,
    n := 0 }

/-- 1 判断ぶんの予測 -/
structure Pred where
  cand  : Array UInt64
  set   : Array Nat
  p     : Array UInt32
  apmK  : Array Nat
  apmF  : Array UInt32
  freq  : Array UInt32
  total : UInt32
  idx   : Array Nat
  x     : Array UInt32

/-- 32 ビットの 2 の補数を 64 ビットへ符号拡張する。 -/
@[inline] def sext (x : UInt32) : UInt64 := (x.toUInt64 ^^^ 0x80000000) - 0x80000000

/-- 特徴 1 個ぶんの入力を積む。 -/
@[inline] def pushInput (tab : Array UInt32) (i : Nat) (id v : UInt64)
    (idx : Array Nat) (x : Array UInt32) : Array Nat × Array UInt32 :=
  let k := i * 4194304 + (mix64 v id >>> 42).toNat
  let p := tab.getD k 0 >>> 20
  (idx.push k, (x.push (stretchTab.getD p.toNat 0 - 2048)).push ((p >>> 1) - 1024))

def predict (tab w apm : Array UInt32) (cur mask own opp last par hs : UInt64) : Pred := Id.run do
  let heights := (List.range 7).foldl (fun a c => a * 8 + hgt hs c.toUInt64) 0
  let u1 := above hs opp 1
  let u2 := above hs own 1
  let u3 := above hs opp 2
  let u4 := above hs own 2
  let lowv := mix64 (low hs own) (low hs opp)
  let hm := mix64 (mix64 heights own) opp
  let oo := mix64 own opp
  let mut cand : Array UInt64 := Array.mkEmpty 7
  for c in ([3, 2, 4, 1, 5, 0, 6] : List UInt64) do
    if hgt hs c < 6 then cand := cand.push c
  let m := cand.size
  let mut set : Array Nat := Array.mkEmpty 7
  let mut idx : Array Nat := Array.mkEmpty (12 * m)
  let mut x : Array UInt32 := Array.mkEmpty (25 * m)
  let mut dot : Array UInt64 := Array.mkEmpty 7
  let mut top : UInt64 := 0
  for j in [0:m] do
    let c := cand.getD j 0
    let h := hgt hs c
    let s := (c * 8 + h).toNat
    set := set.push s
    let relMask : UInt64 := (1 <<< (6 - h)) - 1
    let relOwn := (own >>> (c * 7 + h)) &&& relMask
    let relOpp := (opp >>> (c * 7 + h)) &&& relMask
    let base : UInt64 := ((u1 >>> c) &&& (1 : UInt64)) ||| (((u2 >>> c) &&& (1 : UInt64)) <<< 1) |||
                (((u3 >>> c) &&& (1 : UInt64)) <<< 2) ||| (((u4 >>> c) &&& (1 : UInt64)) <<< 3)
    let same : UInt64 := if c = last then 1 else 0
    let a1 := around cur mask c h 1
    let a2 := around cur mask c h 2
    let lo : UInt64 := (if c = 0 then 0 else c - 1) * 7
    let bm : UInt64 := (1 <<< (((if c < 5 then c else 5) + 2) * 7 - lo)) - 1
    (idx, x) := pushInput tab 0 15 ((a1 <<< 5) ||| (base <<< 1) ||| same) idx x
    (idx, x) := pushInput tab 1 14 (hm * 8 + c) idx x
    (idx, x) := pushInput tab 2 21 (mix64 a1 a2) idx x
    (idx, x) := pushInput tab 3 10 (oo * 8 + c) idx x
    (idx, x) := pushInput tab 4 18 (lowv * 64 + c * 8 + h) idx x
    (idx, x) := pushInput tab 5 4 (((relOwn <<< 6) ||| relOpp) * 8 + h) idx x
    (idx, x) := pushInput tab 6 7 (heights * 8 + c) idx x
    (idx, x) := pushInput tab 7 13 (mix64 ((cur >>> lo) &&& bm) ((mask >>> lo) &&& bm) * 8 + c) idx x
    (idx, x) := pushInput tab 8 5 a1 idx x
    (idx, x) := pushInput tab 9 20 (hm * 64 + last * 8 + c) idx x
    (idx, x) := pushInput tab 10 8 ((last * 8 + par) * 8 + c) idx x
    (idx, x) := pushInput tab 11 0 c idx x
    x := x.push 256
    let mut sum : UInt64 := 0
    for t in [0:25] do
      sum := sum + sext (w.getD (s * 25 + t) 0) * sext (x.getD (j * 25 + t) 0)
    -- dotU = clamp(sum >> 16, -4096, 4096) + 4096
    let t := (sum + 0x8000000000000000) >>> 16
    let lim : UInt64 := 0x800000000000 - 4096
    let dotU : UInt64 := if t < lim then 0 else if t > lim + 8192 then 8192 else t - lim
    dot := dot.push dotU
    if dotU >>> 8 > top then top := dotU >>> 8
  let mut e : Array UInt64 := Array.mkEmpty 7
  let mut sumE : UInt64 := 0
  for j in [0:m] do
    let d := dot.getD j 0
    let v := expTab.getD (d &&& 255).toNat 0 >>> (top - (d >>> 8))
    let v := if v < 64 then 64 else v
    e := e.push v
    sumE := sumE + v
  let mut ps : Array UInt32 := Array.mkEmpty 7
  let mut apmK : Array Nat := Array.mkEmpty 7
  let mut apmF : Array UInt32 := Array.mkEmpty 7
  let mut freq : Array UInt32 := Array.mkEmpty 7
  let mut total : UInt32 := 0
  for j in [0:m] do
    let q := e.getD j 0 * 4096 / sumE
    let p : UInt32 := if q < 1 then 1 else if q > 4095 then 4095 else q.toUInt32
    let st := stretchTab.getD p.toNat 0
    let same : Nat := if cand.getD j 0 = last then 1 else 0
    let ctx := set.getD j 0 * 2 + same
    let k := ctx * 33 + (st >>> 7).toNat
    let f := st &&& 127
    let a := (apm.getD k 0 * (128 - f) + apm.getD (k + 1) 0 * f) >>> 11
    let raw := a + 3 * p
    let raw := if raw < 4 then 4 else raw
    let fr := raw >>> 1
    let fr := if fr < 2 then 2 else fr
    ps := ps.push p
    apmK := apmK.push k
    apmF := apmF.push f
    freq := freq.push fr
    total := total + fr
  return { cand, set, p := ps, apmK, apmF, freq, total, idx, x }

/-- (記号, その手前までの累積頻度) -/
def findSym (f : Array UInt32) (v : UInt32) : Nat → Nat → UInt32 → Nat × UInt32
  | 0, s, acc => (s, acc)
  | k+1, s, acc =>
    if s + 1 < f.size ∧ acc + f.getD s 0 ≤ v then findSym f v k (s + 1) (acc + f.getD s 0)
    else (s, acc)

/-- range < 2^24 の間、1 バイトずつ読み足す。(pos, range, code) -/
def norm (buf : ByteArray) : Nat → Nat → UInt32 → UInt32 → Nat × UInt32 × UInt32
  | 0, pos, range, code => (pos, range, code)
  | k+1, pos, range, code =>
    if range < 0x1000000 then norm buf k (pos + 1) (range <<< 8) ((code <<< 8) ||| getByte buf pos)
    else (pos, range, code)

/-- 重みの更新。delta = (x * err * lr + 0x8000) >> 16 -/
def updW (x : Array UInt32) (xb wb : Nat) (m : UInt32) (w : Array UInt32) : Array UInt32 := Id.run do
  let mut w := w
  for t in [0:25] do
    let v := x.getD (xb + t) 0 * m + 0x8000
    let delta := ((v + 0x80000000) >>> 16) - 0x8000
    w := w.modify (wb + t) (· + delta)
  return w

def updTab (idx : Array Nat) (ib : Nat) (y : Bool) (tab : Array UInt32) : Array UInt32 := Id.run do
  let mut tab := tab
  for i in [0:12] do
    let k := idx.getD (ib + i) 0
    let e := tab.getD k 0
    let n := e &&& 1023
    let p := e >>> 10
    let d := 2 * n + 3
    let p := if y then p + (4194303 - p) * 2 / d else p - p * 2 / d
    tab := tab.set! k ((p <<< 10) ||| (if n < 6 then n + 1 else n))
  return tab

@[inline] def updApm1 (y : Bool) (wt a : UInt32) : UInt32 :=
  if y then a + (((65520 - a) * wt) >>> 13) else a - ((a * wt + 8191) >>> 13)

/-- 正解が候補の a 番目のときのモデル更新。 -/
def update (pr : Pred) (a : Nat) (n : UInt32) (tab w apm : Array UInt32) :
    Array UInt32 × Array UInt32 × Array UInt32 := Id.run do
  let lr : UInt32 := 16 + 131072 / (n + 4096)
  let mut tab := tab
  let mut w := w
  let mut apm := apm
  for j in [0:pr.cand.size] do
    let y : Bool := j == a
    let err : UInt32 := (if y then 4096 else 0) - pr.p.getD j 0
    w := updW pr.x (j * 25) (pr.set.getD j 0 * 25) (err * lr) w
    tab := updTab pr.idx (j * 12) y tab
    let k := pr.apmK.getD j 0
    let f := pr.apmF.getD j 0
    apm := apm.modify k (updApm1 y (128 - f))
    apm := apm.modify (k + 1) (updApm1 y f)
  return (tab, w, apm)

/-- 番号を 1 つ復号し、モデルを更新する。配列は一本の流れで受け渡す。 -/
def BDec.step (d : BDec) (pr : Pred) : Nat × BDec :=
  match d with
  | ⟨buf, pos, range, code, tab, w, apm, n⟩ =>
    let r := range / pr.total
    let q := code / r
    let v := if q < pr.total then q else pr.total - 1
    let sa := findSym pr.freq v pr.freq.size 0 0
    let a := sa.1
    let nx := norm buf 4 pos (r * pr.freq.getD a 0) (code - r * sa.2)
    let up := update pr a n tab w apm
    match up with
    | (tab, w, apm) => (a, ⟨buf, nx.1, nx.2.1, nx.2.2, tab, w, apm, n + 1⟩)

/-- 次に打つ列。即勝ち → 相手の即勝ちを止める → モデル。 -/
def BDec.next (d : BDec) (p : Pos) (last par : Nat) : Nat × BDec :=
  let cur := p.cur.toUInt64
  let mask := p.mask.toUInt64
  let poss := (mask + botMask) &&& boardMask
  let own := winningPosition cur mask
  let opp := winningPosition (cur ^^^ mask) mask
  let wins := own &&& poss
  let must := if wins ≠ 0 then wins else opp &&& poss
  if must ≠ 0 then
    let c := ([3, 2, 4, 1, 5, 0, 6] : List Nat).find? (fun c =>
      must &&& ((63 : UInt64) <<< (7 * c.toUInt64)) ≠ 0)
    (c.getD 7, d)
  else
    let pr := predict d.tab d.w d.apm cur mask own opp last.toUInt64 par.toUInt64 (packHeights mask)
    let cand := pr.cand
    match d.step pr with
    | (a, d') => ((cand.getD a 7).toNat, d')

end C4
