import LeanProofs.Table
namespace C4

/-! # 左右対称: 鏡像の局面は勝ち負けが同じ (7×6) -/

/-- ビット位置の左右反転 (列 c ↔ 列 6-c)。 -/
def mi (i : Nat) : Nat := 7 * (6 - i / 7) + i % 7

theorem mi_lt {i : Nat} (h : i < 49) : mi i < 49 := by
  simp only [mi]; omega

theorem mi_mi {i : Nat} (h : i < 49) : mi (mi i) = i := by
  simp only [mi]; omega

/-- x と y は互いに鏡像で、どちらも盤内のビットだけを持つ。 -/
structure Mir (x y : Nat) : Prop where
  bit : ∀ i, i < 49 → x.testBit i = y.testBit (mi i)
  okL : ∀ i, x.testBit i = true → i < 49 ∧ i % 7 ≠ 6
  okR : ∀ i, y.testBit i = true → i < 49 ∧ i % 7 ≠ 6

theorem Mir.symm {x y : Nat} (h : Mir x y) : Mir y x where
  bit i hi := by rw [h.bit (mi i) (mi_lt hi), mi_mi hi]
  okL := h.okR
  okR := h.okL

theorem Mir.back {x y j : Nat} (h : Mir x y) (hj : y.testBit j = true) :
    j < 49 ∧ j % 7 ≠ 6 ∧ x.testBit (mi j) = true := by
  have r := h.okR j hj
  refine ⟨r.1, r.2, ?_⟩
  rw [h.bit (mi j) (mi_lt r.1), mi_mi r.1]
  exact hj

theorem Mir.zero {x : Nat} (h : Mir x 0) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  cases hb : x.testBit i with
  | false => rfl
  | true =>
      have k := h.bit i (h.okL i hb).1
      rw [hb, Nat.zero_testBit] at k
      exact k

theorem ok_xor {a b : Nat}
    (ha : ∀ i, a.testBit i = true → i < 49 ∧ i % 7 ≠ 6)
    (hb : ∀ i, b.testBit i = true → i < 49 ∧ i % 7 ≠ 6) :
    ∀ i, (a ^^^ b).testBit i = true → i < 49 ∧ i % 7 ≠ 6 := by
  intro i h
  rw [Nat.testBit_xor] at h
  cases e : a.testBit i with
  | true => exact ha i e
  | false =>
      rw [e, Bool.false_xor] at h
      exact hb i h

theorem ok_or {a b : Nat}
    (ha : ∀ i, a.testBit i = true → i < 49 ∧ i % 7 ≠ 6)
    (hb : ∀ i, b.testBit i = true → i < 49 ∧ i % 7 ≠ 6) :
    ∀ i, (a ||| b).testBit i = true → i < 49 ∧ i % 7 ≠ 6 := by
  intro i h
  rw [Nat.testBit_or] at h
  cases e : a.testBit i with
  | true => exact ha i e
  | false =>
      rw [e, Bool.false_or] at h
      exact hb i h

theorem Mir.xor {a b c d : Nat} (h : Mir a b) (k : Mir c d) : Mir (a ^^^ c) (b ^^^ d) where
  bit i hi := by rw [Nat.testBit_xor, Nat.testBit_xor, h.bit i hi, k.bit i hi]
  okL := ok_xor h.okL k.okL
  okR := ok_xor h.okR k.okR

theorem Mir.or {a b c d : Nat} (h : Mir a b) (k : Mir c d) : Mir (a ||| c) (b ||| d) where
  bit i hi := by rw [Nat.testBit_or, Nat.testBit_or, h.bit i hi, k.bit i hi]
  okL := ok_or h.okL k.okL
  okR := ok_or h.okR k.okR

/-! ## 着手するマス -/

theorem cell_bit (p : Pos) (c i : Nat) :
    (g76.cell p c).testBit i =
      (decide (c * 7 ≤ i) && decide (i - c * 7 < 6) &&
        ((p.mask >>> (c * 7)) + 1).testBit (i - c * 7)) := by
  show ((p.mask + 1 <<< (c * 7)) &&& ((2 ^ 6 - 1) <<< (c * 7))).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : c * 7 ≤ i
  · have e : (p.mask + 1 <<< (c * 7)).testBit i =
        ((p.mask >>> (c * 7)) + 1).testBit (i - c * 7) := by
      have e1 : (p.mask >>> (c * 7)) + 1 = (p.mask + 1 <<< (c * 7)) >>> (c * 7) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
          Nat.one_mul, Nat.add_div_right _ (Nat.two_pow_pos _)]
      rw [e1, Nat.testBit_shiftRight, Nat.add_sub_cancel' h]
    rw [e]
    cases ((p.mask >>> (c * 7)) + 1).testBit (i - c * 7) <;> simp [h]
  · simp [h]

theorem low_succ (a r : Nat) (hr : r < 6) :
    (a + 1).testBit r = ((a % 2 ^ 6 + 1) % 2 ^ 6).testBit r := by
  have e : (a % 2 ^ 6 + 1) % 2 ^ 6 = (a + 1) % 2 ^ 6 := by omega
  rw [e, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and]

theorem and3_false {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) (b : Bool) :
    (decide P && decide Q && b) = false := by
  by_cases hp : P
  · have hq : ¬Q := fun hq => h ⟨hp, hq⟩
    simp [hq]
  · simp [hp]

theorem cell_ok {p : Pos} {c : Nat} (hc : c < 7) :
    ∀ i, (g76.cell p c).testBit i = true → i < 49 ∧ i % 7 ≠ 6 := by
  intro i h
  rw [cell_bit] at h
  have h1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  have a : c * 7 ≤ i := of_decide_eq_true h1.1
  have b : i - c * 7 < 6 := of_decide_eq_true h1.2
  constructor <;> omega

theorem mir_cell {p q : Pos} {c : Nat} (h : Mir p.mask q.mask) (hc : c < 7) :
    Mir (g76.cell p c) (g76.cell q (6 - c)) where
  okL := cell_ok hc
  okR := cell_ok (by omega)
  bit i hi := by
    have hm : (p.mask >>> (c * 7)) % 2 ^ 6 = (q.mask >>> ((6 - c) * 7)) % 2 ^ 6 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      by_cases hr : r < 6
      · have k := h.bit (c * 7 + r) (by omega)
        have e : mi (c * 7 + r) = (6 - c) * 7 + r := by simp only [mi]; omega
        rw [e] at k
        rw [k]
      · simp [hr]
    have key : ∀ r, r < 6 → ((p.mask >>> (c * 7)) + 1).testBit r =
        ((q.mask >>> ((6 - c) * 7)) + 1).testBit r := fun r hr =>
      (low_succ _ r hr).trans
        ((congrArg (fun z => ((z + 1) % 2 ^ 6).testBit r) hm).trans (low_succ _ r hr).symm)
    rw [cell_bit, cell_bit]
    by_cases hr : c * 7 ≤ i ∧ i - c * 7 < 6
    · obtain ⟨h1, h2⟩ := hr
      have e : mi i - (6 - c) * 7 = i - c * 7 := by simp only [mi]; omega
      have h3 : (6 - c) * 7 ≤ mi i := by simp only [mi]; omega
      rw [e, key _ h2, decide_eq_true h1, decide_eq_true h3]
    · have hr' : ¬((6 - c) * 7 ≤ mi i ∧ mi i - (6 - c) * 7 < 6) := by
        simp only [mi]; omega
      rw [and3_false hr, and3_false hr']

/-! ## 4連 -/

def alV (x d : Nat) : Nat := (x &&& (x >>> d)) &&& ((x &&& (x >>> d)) >>> (2 * d))

theorem al_eq (x d : Nat) : al x d = !(alV x d == 0) := rfl

theorem alV_bit (x d i : Nat) : (alV x d).testBit i =
    (x.testBit i && x.testBit (d + i) &&
      (x.testBit (2 * d + i) && x.testBit (d + (2 * d + i)))) := by
  simp only [alV, Nat.testBit_and, Nat.testBit_shiftRight]

theorem al_false (x d : Nat) : al x d = false ↔
    ∀ i, ¬(x.testBit i = true ∧ x.testBit (d + i) = true ∧
      x.testBit (2 * d + i) = true ∧ x.testBit (d + (2 * d + i)) = true) := by
  constructor
  · intro h i hb
    rw [al_eq] at h
    have h0 : alV x d = 0 := by
      cases hq : (alV x d == 0) with
      | true => exact eq_of_beq hq
      | false => rw [hq] at h; exact absurd h (by decide)
    have k := alV_bit x d i
    rw [h0, Nat.zero_testBit, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at k
    exact absurd k (by decide)
  · intro h
    have h0 : alV x d = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      cases hb : (alV x d).testBit i with
      | false => rfl
      | true =>
          rw [alV_bit] at hb
          have a := Bool.and_eq_true_iff.mp hb
          have b := Bool.and_eq_true_iff.mp a.1
          have c := Bool.and_eq_true_iff.mp a.2
          exact absurd ⟨b.1, b.2, c.1, c.2⟩ (h i)
    exact (al_eq x d).trans (congrArg (fun n => !(n == 0)) h0)

theorem bitAt {x a b : Nat} (h : x.testBit a = true) (e : a = b) : x.testBit b = true := by
  rw [← e]; exact h

/-- 縦・横はそのまま、斜めは間隔 6 と 8 が入れ替わる。 -/
theorem al_mir {x y : Nat} (h : Mir x y) (d e : Nat)
    (hd : (d = 1 ∧ e = 1) ∨ (d = 7 ∧ e = 7) ∨ (d = 6 ∧ e = 8) ∨ (d = 8 ∧ e = 6))
    (hx : al x d = false) : al y e = false := by
  rw [al_false] at hx ⊢
  intro i hb
  obtain ⟨l0, m0, t0⟩ := h.back hb.1
  obtain ⟨l1, m1, t1⟩ := h.back hb.2.1
  obtain ⟨l2, m2, t2⟩ := h.back hb.2.2.1
  obtain ⟨l3, m3, t3⟩ := h.back hb.2.2.2
  clear hb
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx (mi i) ⟨t0, bitAt t1 (by simp only [mi]; omega),
      bitAt t2 (by simp only [mi]; omega), bitAt t3 (by simp only [mi]; omega)⟩
  all_goals
    exact hx _ ⟨t3, bitAt t2 (by simp only [mi]; omega),
      bitAt t1 (by simp only [mi]; omega), bitAt t0 (by simp only [mi]; omega)⟩

theorem line4_false {x y : Nat} (h : Mir x y) (hx : g76.line4 x = false) :
    g76.line4 y = false := by
  have hx' : (al x 1 || al x 6 || al x 7 || al x 8) = false := hx
  have a := Bool.or_eq_false_iff.mp hx'
  have b := Bool.or_eq_false_iff.mp a.1
  have c := Bool.or_eq_false_iff.mp b.1
  have r1 := al_mir h 1 1 (by omega) c.1
  have r8 := al_mir h 6 8 (by omega) c.2
  have r7 := al_mir h 7 7 (by omega) b.2
  have r6 := al_mir h 8 6 (by omega) a.2
  show (al y 1 || al y 6 || al y 7 || al y 8) = false
  exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr
    ⟨Bool.or_eq_false_iff.mpr ⟨r1, r6⟩, r7⟩, r8⟩

/-! ## 局面 -/

structure MirP (p q : Pos) : Prop where
  cur  : Mir p.cur q.cur
  mask : Mir p.mask q.mask

theorem MirP.symm {p q : Pos} (m : MirP p q) : MirP q p := ⟨m.cur.symm, m.mask.symm⟩

theorem mirP_play {p q : Pos} {c : Nat} (m : MirP p q) (hc : c < 7) :
    MirP (g76.play p c) (g76.play q (6 - c)) :=
  ⟨m.cur.xor m.mask, m.mask.or (mir_cell m.mask hc)⟩

theorem legal_iff (p : Pos) (c : Nat) :
    g76.legal p c = true ↔ c < 7 ∧ g76.cell p c ≠ 0 := by
  show (decide (c < 7) && decide (g76.cell p c ≠ 0)) = true ↔ _
  rw [Bool.and_eq_true_iff]
  exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩,
         fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩

theorem legal_mir {p q : Pos} {c : Nat} (m : MirP p q) (h : g76.legal p c = true) :
    g76.legal q (6 - c) = true := by
  obtain ⟨hc, hz⟩ := (legal_iff p c).mp h
  refine (legal_iff q (6 - c)).mpr ⟨by omega, fun h0 => hz ?_⟩
  have k := mir_cell m.mask hc
  rw [h0] at k
  exact k.zero

theorem moveWins_mir {p q : Pos} {c : Nat} (m : MirP p q) (h : g76.moveWins p c = true) :
    g76.moveWins q (6 - c) = true := by
  have h' : (g76.legal p c && g76.line4 (p.cur ||| g76.cell p c)) = true := h
  obtain ⟨hl, h4⟩ := Bool.and_eq_true_iff.mp h'
  have hc := ((legal_iff p c).mp hl).1
  have hq : g76.line4 (q.cur ||| g76.cell q (6 - c)) = true := by
    cases e : g76.line4 (q.cur ||| g76.cell q (6 - c)) with
    | true => rfl
    | false =>
        have k := line4_false (m.cur.or (mir_cell m.mask hc)).symm e
        rw [h4] at k
        exact absurd k (by decide)
  show (g76.legal q (6 - c) && g76.line4 (q.cur ||| g76.cell q (6 - c))) = true
  exact Bool.and_eq_true_iff.mpr ⟨legal_mir m hl, hq⟩

theorem lose_step {p q : Pos} (m : MirP p q)
    (hex : ∃ c, g76.legal p c = true)
    (h1 : ∀ c, g76.legal p c = true → g76.moveWins p c = false)
    (ih : ∀ c, g76.legal p c = true → ∀ q', MirP (g76.play p c) q' → Win g76 q') :
    Lose g76 q := by
  refine Lose.mk q ?_ ?_ ?_
  · obtain ⟨c, hc⟩ := hex
    exact ⟨6 - c, legal_mir m hc⟩
  · intro c hc
    cases e : g76.moveWins q c with
    | false => rfl
    | true =>
        have k := moveWins_mir m.symm e
        rw [h1 _ (legal_mir m.symm hc)] at k
        exact absurd k (by decide)
  · intro c hc
    exact ih (6 - c) (legal_mir m.symm hc) _
      (mirP_play m.symm ((legal_iff q c).mp hc).1).symm

theorem win_mir {p q : Pos} (m : MirP p q) (h : Win g76 p) : Win g76 q :=
  Win.rec (g := g76)
    (motive_1 := fun p _ => ∀ q, MirP p q → Win g76 q)
    (motive_2 := fun p _ => ∀ q, MirP p q → Lose g76 q)
    (fun _ c hw q m => Win.now q (6 - c) (moveWins_mir m hw))
    (fun p c hl _ ih q m => Win.next q (6 - c) (legal_mir m hl)
      (ih _ (mirP_play m ((legal_iff p c).mp hl).1)))
    (fun _ hex h1 _ ih _ m => lose_step m hex h1 ih)
    h q m

theorem lose_mir {p q : Pos} (m : MirP p q) (h : Lose g76 p) : Lose g76 q := by
  cases h with
  | mk _ hex h1 h2 => exact lose_step m hex h1 (fun c hc _ m' => win_mir m' (h2 c hc))

/-! ## 表の検索 -/

/-- x と y が互いに鏡像か (実行時の確認)。 -/
def chkMir (x y : Nat) : Bool :=
  (decide (x < 2 ^ 49) && decide (y < 2 ^ 49)) &&
  (List.range 49).all (fun i =>
    (x.testBit i == y.testBit (mi i)) && (!x.testBit i || decide (i % 7 ≠ 6)))

theorem lt_of_bit {z i : Nat} (hz : z < 2 ^ 49) (hb : z.testBit i = true) : i < 49 := by
  apply Nat.lt_of_not_le
  intro hle
  have k := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hle))
  rw [hb] at k
  exact absurd k (by decide)

theorem chkMir_sound {x y : Nat} (h : chkMir x y = true) : Mir x y := by
  unfold chkMir at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hx : x < 2 ^ 49 := of_decide_eq_true h2.1
  have hy : y < 2 ^ 49 := of_decide_eq_true h2.2
  have ha : ∀ i, i < 49 → ((x.testBit i == y.testBit (mi i)) = true ∧
      (!x.testBit i || decide (i % 7 ≠ 6)) = true) := fun i hi =>
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.2 i (List.mem_range.mpr hi))
  have hbit : ∀ i, i < 49 → x.testBit i = y.testBit (mi i) := fun i hi =>
    eq_of_beq (ha i hi).1
  have hL : ∀ i, x.testBit i = true → i < 49 ∧ i % 7 ≠ 6 := by
    intro i hb
    have hi := lt_of_bit hx hb
    have t := (ha i hi).2
    rw [hb] at t
    exact ⟨hi, of_decide_eq_true t⟩
  refine ⟨hbit, hL, ?_⟩
  intro i hb
  have hi := lt_of_bit hy hb
  have k := hbit (mi i) (mi_lt hi)
  rw [mi_mi hi, hb] at k
  have r := (hL _ k).2
  have e : mi i % 7 = i % 7 := by simp only [mi]; omega
  rw [e] at r
  exact ⟨hi, r⟩

/-- 左右反転の計算。正しさは使わない (`chkMir` が確かめる)。 -/
def mirror (n : Nat) : Nat :=
  let x := n.toUInt64
  (((x &&& 127) <<< 42) ||| (((x >>> 7) &&& 127) <<< 35) |||
   (((x >>> 14) &&& 127) <<< 28) ||| (((x >>> 21) &&& 127) <<< 21) |||
   (((x >>> 28) &&& 127) <<< 14) ||| (((x >>> 35) &&& 127) <<< 7) |||
   ((x >>> 42) &&& 127)).toNat

/-- 局面そのもの、または鏡像が表にあるか。 -/
def lookMir (F : Table) (j : Fact) : Bool :=
  F.contains j ||
  ((F.contains ⟨mirror j.cur, mirror j.mask, j.isW⟩ && chkMir (mirror j.cur) j.cur) &&
    chkMir (mirror j.mask) j.mask)

theorem lookMir_sound (F : Table) (j : Fact) (h : lookMir F j = true) (hF : TableOk g76 F) :
    Holds g76 j := by
  rcases j with ⟨c, k, b⟩
  unfold lookMir at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h1
  · exact hF _ (Table.contains_mem _ _ h1)
  · have h2 := Bool.and_eq_true_iff.mp h1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    have hq : Holds g76 ⟨mirror c, mirror k, b⟩ := hF _ (Table.contains_mem _ _ h3.1)
    have m : MirP ⟨mirror c, mirror k⟩ ⟨c, k⟩ := ⟨chkMir_sound h3.2, chkMir_sound h2.2⟩
    cases b with
    | true => exact win_mir m hq
    | false => exact lose_mir m hq

end C4
