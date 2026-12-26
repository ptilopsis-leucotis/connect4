import LeanProofs.Mirror
import LeanProofs.Decoder
namespace C4

/-! # 検査器と健全性証明
健全性は、どんな `next` に対しても成り立つ `check_sound` が与える。 -/

inductive Mode where
  | w | l | loop (c : Nat)

def Post (g : Geo) : Mode → Pos → Prop
  | .w, p => Win g p
  | .l, p => Lose g p
  | .loop c, p =>
      (∀ c', c ≤ c' → g.legal p c' = true → g.moveWins p c' = false) ∧
      (∀ c', c ≤ c' → g.legal p c' = true → Win g (g.play p c'))

theorem some_eq {α β : Type} {a a' : α} {b b' : β}
    (h : (some (a, b) : Option (α × β)) = some (a', b')) : a = a' ∧ b = b' := by
  injection h with h1
  injection h1 with h2 h3
  exact ⟨h2, h3⟩

/-! ## 検査器
たどる順と表への登録は walk.rs と同じ。`last` は相手の直前の列、`par` はこの局面の親の
L に至った自分の列 (L 局面では、その局面に至った自分の列)。 -/

@[specialize] def check (g : Geo) (look : Table → Fact → Bool) {σ : Type}
    (next : σ → Pos → Nat → Nat → Nat × σ) :
    Nat → Mode → Table → σ → Pos → Nat → Nat → Option (Table × σ)
  | 0, _, _, _, _, _, _ => none
  | n+1, .w, F, s, p, last, par =>
      if look F ⟨p.cur, p.mask, true⟩ = true then some (F, s)
      else
        match next s p last par with
        | (c, s1) =>
          if g.legal p c = true then
            if g.moveWins p c = true then some (F.insert ⟨p.cur, p.mask, true⟩, s1)
            else
              match check g look next n .l F s1 (g.play p c) 0 c with
              | some (F', s') => some (F'.insert ⟨p.cur, p.mask, true⟩, s')
              | none => none
          else none
  | n+1, .l, F, s, p, last, par =>
      if look F ⟨p.cur, p.mask, false⟩ = true then some (F, s)
      else if (List.range g.w).any (fun c => g.legal p c) = true then
        match check g look next n (.loop 0) F s p last par with
        | some (F', s') => some (F'.insert ⟨p.cur, p.mask, false⟩, s')
        | none => none
      else none
  | n+1, .loop c, F, s, p, last, par =>
      if g.w ≤ c then some (F, s)
      else if g.legal p c = true then
        if g.moveWins p c = true then none
        else
          match check g look next n .w F s (g.play p c) c par with
          | some (F', s') => check g look next n (.loop (c+1)) F' s' p last par
          | none => none
      else check g look next n (.loop (c+1)) F s p last par

theorem check_sound (g : Geo) (look : Table → Fact → Bool)
    (hlook : ∀ F j, look F j = true → TableOk g F → Holds g j)
    {σ : Type} (next : σ → Pos → Nat → Nat → Nat × σ) :
    ∀ (n : Nat) (m : Mode) (F : Table) (s : σ) (p : Pos) (last par : Nat) (F' : Table) (s' : σ),
    check g look next n m F s p last par = some (F', s') → TableOk g F → TableOk g F' ∧ Post g m p := by
  intro n
  induction n with
  | zero =>
      intro m F s p last par F' s' h
      simp [check] at h
  | succ n ih =>
      intro m F s p last par F' s' h hF
      cases m with
      | w =>
          simp only [check] at h
          by_cases h1 : look F ⟨p.cur, p.mask, true⟩ = true
          · rw [ite_eq_left h1] at h
            obtain ⟨e1, _⟩ := some_eq h
            subst e1
            exact ⟨hF, hlook _ _ h1 hF⟩
          · rw [ite_eq_right h1] at h
            cases hn : next s p last par with
            | mk c s1 =>
                rw [hn] at h
                simp only at h
                by_cases h3 : g.legal p c = true
                · rw [ite_eq_left h3] at h
                  by_cases h4 : g.moveWins p c = true
                  · rw [ite_eq_left h4] at h
                    obtain ⟨e1, _⟩ := some_eq h
                    subst e1
                    have hW : Win g p := Win.now p c h4
                    exact ⟨tableOk_insert hF hW, hW⟩
                  · rw [ite_eq_right h4] at h
                    cases hr : check g look next n .l F s1 (g.play p c) 0 c with
                    | none => rw [hr] at h; simp at h
                    | some r =>
                        obtain ⟨F1, s2⟩ := r
                        simp only [hr] at h
                        obtain ⟨e1, _⟩ := some_eq h
                        subst e1
                        obtain ⟨hF1, hL⟩ := ih _ _ _ _ _ _ _ _ hr hF
                        have hW : Win g p := Win.next p c h3 hL
                        exact ⟨tableOk_insert hF1 hW, hW⟩
                · rw [ite_eq_right h3] at h
                  simp at h
      | l =>
          simp only [check] at h
          by_cases h1 : look F ⟨p.cur, p.mask, false⟩ = true
          · rw [ite_eq_left h1] at h
            obtain ⟨e1, _⟩ := some_eq h
            subst e1
            exact ⟨hF, hlook _ _ h1 hF⟩
          · rw [ite_eq_right h1] at h
            by_cases h2 : (List.range g.w).any (fun c => g.legal p c) = true
            · rw [ite_eq_left h2] at h
              cases hr : check g look next n (.loop 0) F s p last par with
              | none => rw [hr] at h; simp at h
              | some r =>
                  obtain ⟨F1, s1⟩ := r
                  simp only [hr] at h
                  obtain ⟨e1, _⟩ := some_eq h
                  subst e1
                  obtain ⟨hF1, hP1, hP2⟩ := ih _ _ _ _ _ _ _ _ hr hF
                  have hex : ∃ c, g.legal p c = true := by
                    rw [List.any_eq_true] at h2
                    obtain ⟨c, _, hc⟩ := h2
                    exact ⟨c, hc⟩
                  have hL : Lose g p :=
                    Lose.mk p hex (fun c hc => hP1 c (Nat.zero_le c) hc)
                      (fun c hc => hP2 c (Nat.zero_le c) hc)
                  exact ⟨tableOk_insert hF1 hL, hL⟩
            · rw [ite_eq_right h2] at h
              simp at h
      | loop c =>
          simp only [check] at h
          by_cases h1 : g.w ≤ c
          · rw [ite_eq_left h1] at h
            obtain ⟨e1, _⟩ := some_eq h
            subst e1
            have hv : ∀ c', c ≤ c' → g.legal p c' = true → False := by
              intro c' hc' hl
              have := Geo.legal_lt hl
              omega
            exact ⟨hF, fun c' hc' hl => (hv c' hc' hl).elim,
                       fun c' hc' hl => (hv c' hc' hl).elim⟩
          · rw [ite_eq_right h1] at h
            by_cases h2 : g.legal p c = true
            · rw [ite_eq_left h2] at h
              by_cases h3 : g.moveWins p c = true
              · rw [ite_eq_left h3] at h
                simp at h
              · rw [ite_eq_right h3] at h
                cases hr : check g look next n .w F s (g.play p c) c par with
                | none => rw [hr] at h; simp at h
                | some r =>
                    obtain ⟨F1, s1⟩ := r
                    simp only [hr] at h
                    obtain ⟨hF1, hW⟩ := ih _ _ _ _ _ _ _ _ hr hF
                    obtain ⟨hF2, hP1, hP2⟩ := ih _ _ _ _ _ _ _ _ h hF1
                    refine ⟨hF2, fun c' hc' hl => ?_, fun c' hc' hl => ?_⟩
                    · by_cases he : c' = c
                      · subst he
                        simpa using h3
                      · exact hP1 c' (by omega) hl
                    · by_cases he : c' = c
                      · subst he
                        exact hW
                      · exact hP2 c' (by omega) hl
            · rw [ite_eq_right h2] at h
              obtain ⟨hF2, hP1, hP2⟩ := ih _ _ _ _ _ _ _ _ h hF
              refine ⟨hF2, fun c' hc' hl => ?_, fun c' hc' hl => ?_⟩
              · by_cases he : c' = c
                · subst he
                  exact absurd hl h2
                · exact hP1 c' (by omega) hl
              · by_cases he : c' = c
                · subst he
                  exact absurd hl h2
                · exact hP2 c' (by omega) hl

def verify (s : String) : Bool :=
  (check g76 lookMir BDec.next 2000 .l (∅ : Table) (BDec.init (unpack s.toUTF8)) (g76.play ⟨0, 0⟩ 3) 0 3).isSome

theorem verify_sound {s : String} (h : verify s = true) : Win g76 ⟨0, 0⟩ := by
  unfold verify at h
  cases hr : check g76 lookMir BDec.next 2000 .l (∅ : Table) (BDec.init (unpack s.toUTF8))
      (g76.play ⟨0, 0⟩ 3) 0 3 with
  | none => rw [hr] at h; simp at h
  | some r =>
      obtain ⟨F, d⟩ := r
      have hE : TableOk g76 (∅ : Table) := fun x hx => by simp at hx
      exact Win.next _ 3 (by decide)
        (check_sound _ _ lookMir_sound _ _ _ _ _ _ _ _ _ _ hr hE).2

end C4
