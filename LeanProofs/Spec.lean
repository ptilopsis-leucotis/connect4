/-! Connect Four: bitboard 上の仕様。列ごとに h+1 ビット(最上段は番兵)。
    `cur` = 手番側の石、`mask` = 全石。 -/
namespace C4

structure Geo where
  w : Nat
  h : Nat

structure Pos where
  cur  : Nat
  mask : Nat

def Geo.stride (g : Geo) : Nat := g.h + 1
def Geo.bottomCol (g : Geo) (c : Nat) : Nat := 1 <<< (c * g.stride)
def Geo.colMask (g : Geo) (c : Nat) : Nat := (2 ^ g.h - 1) <<< (c * g.stride)

/-- 列 c に石を落としたときに新しく占める1マス(満杯なら 0)。 -/
def Geo.cell (g : Geo) (p : Pos) (c : Nat) : Nat :=
  (p.mask + g.bottomCol c) &&& g.colMask c

def Geo.legal (g : Geo) (p : Pos) (c : Nat) : Bool :=
  decide (c < g.w) && decide (g.cell p c ≠ 0)

/-- 次の手番は相手: 相手の石 = mask ^^^ cur。 -/
def Geo.play (g : Geo) (p : Pos) (c : Nat) : Pos :=
  ⟨p.cur ^^^ p.mask, p.mask ||| g.cell p c⟩

/-- x の中に、間隔 d の4連があるか(縦 d=1, 横 d=h+1, 斜め d=h, h+2)。
    番兵ビットは常に空なので、列をまたぐ偽の4連はできない。 -/
def al (x d : Nat) : Bool :=
  let m := x &&& (x >>> d)
  !((m &&& (m >>> (2 * d))) == 0)

def Geo.line4 (g : Geo) (x : Nat) : Bool :=
  al x 1 || al x g.h || al x g.stride || al x (g.h + 2)

/-- 列 c に打つと手番側が4連を完成させる。 -/
def Geo.moveWins (g : Geo) (p : Pos) (c : Nat) : Bool :=
  g.legal p c && g.line4 (p.cur ||| g.cell p c)

mutual
/-- 手番側が強制勝ちできる。 -/
inductive Win (g : Geo) : Pos → Prop
  | now  (p : Pos) (c : Nat) (h : g.moveWins p c = true) : Win g p
  | next (p : Pos) (c : Nat) (hl : g.legal p c = true) (h : Lose g (g.play p c)) : Win g p
/-- 手番側が必ず負ける(合法手があり、どの手も即勝ちでなく、相手が強制勝ち)。 -/
inductive Lose (g : Geo) : Pos → Prop
  | mk (p : Pos) (hex : ∃ c, g.legal p c = true)
      (h1 : ∀ c, g.legal p c = true → g.moveWins p c = false)
      (h2 : ∀ c, g.legal p c = true → Win g (g.play p c)) : Lose g p
end

theorem Geo.legal_lt {g : Geo} {p : Pos} {c : Nat} (h : g.legal p c = true) : c < g.w := by
  simp [Geo.legal] at h
  exact h.1

def g76 : Geo := ⟨7, 6⟩

end C4
