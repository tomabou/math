import Rank2.Forest.Tie

/-! A permanent obstruction uses actual columns, so it survives a change
of the common probe. A retained tree only costs its own number of sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {m : ℕ} {J T U K : Type} [Field K] {A B : Support m}
    {P : Palette m U T K} {R : Matrix (Line m) J K} {ρ : J → U}

inductive Seal (B : Support m) (J : Type)
  | two (p q : Line m) (c d : J) (hp : B p.1 = true) (hq : B q.1 = true)
  | self (i : Fin m) (c d : J) (hi : B i = true)
  | locked (W : Support m) (D : Tree W) (c : J) (a : Fin m → Fin 2)
      (i j : Fin m) (u : Tag) (hw : Inside W B) (hi : W i = true) (hj : W j = true)

namespace Seal

def guards (ρ : J → U) : Seal B J → List (Test (Key m U T))
  | .two p q c d _ _ => [.single (minor p q (ρ c) (ρ d))]
  | .self i c d _ => [.single (outward (ρ c) (ρ d) i i false)]
  | .locked _ D c a i j u _ _ _ =>
    bad D (ρ c) (ρ c) i j u :: tie D (ρ c) a

def enlarge (h : Inside B A) : Seal B J → Seal A J
  | .two p q c d hp hq => .two p q c d (h _ hp) (h _ hq)
  | .self i c d hi => .self i c d (h _ hi)
  | .locked W D c a i j u hw hi hj =>
    .locked W D c a i j u (fun v hv => h v (hw v hv)) hi hj

theorem enlarge_guards (h : Inside B A) (a : Seal B J) :
    guards (T := T) ρ (a.enlarge h) = guards ρ a := by cases a <;> rfl

theorem pos {p : Fin m} (hp : B p = true) : 0 < count B :=
  Finset.card_pos.mpr ⟨p,by simp [hp]⟩

theorem size_mono (h : Inside B A) : count B ≤ count A := by
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun k _ => h k))

theorem guards_weight (z : Seal B J) :
    weight (guards (T := T) ρ z) ≤ 24234*count B := by
  cases z with
  | two p q c d hp hq =>
    rw [guards,weight_cons,weight_nil,Test.weight_single]
    have := minor_weight (p := p) (q := q) (c := ρ c) (d := ρ d) (T := T)
    have := pos hp
    omega
  | self i c d hi =>
    rw [guards,weight_cons,weight_nil,Test.weight_single]
    have := outward_weight (i := i) (j := i) (c := ρ c) (d := ρ d) (T := T) false
    have := pos hi
    omega
  | locked W D c a i j u hw hi hj =>
    rw [guards,weight_cons]
    have := bad_size (D := D) (T := T) (ρ c) (ρ c) u hi hj
    have := tie_weight (D := D) (T := T) (c := ρ c) (a := a)
    have := size_mono hw
    omega

theorem enforce (hρ : ∀ j, actual R j = probe P (ρ j)) {a : Seal B J}
    (h : Clear P.read (guards ρ a)) : Permanent B P.C R := by
  cases a with
  | two p q c d hp hq =>
    simp only [guards,clear_cons,Test.value_single,minor_value] at h
    exact .two ⟨c,d,p,q,hp,hq,by rw [hρ,hρ]; exact h.1⟩
  | self i c d hi =>
    simp only [guards,clear_cons,Test.value_single,outward_a] at h
    exact .self hi ⟨c,d,by rw [hρ,hρ]; exact h.1⟩
  | locked W D c a i j u hw hi hj =>
    rw [guards,clear_cons] at h
    obtain ⟨hl,ho⟩ := tie_safe h.2
    exact .probe W D c hw (by rw [hρ]; exact hl) (by rw [hρ]; exact ho)
      (by rw [hρ]; exact certifies ho hi hj h.1)

theorem available (hρ : ∀ j, actual R j = probe P (ρ j)) (h : Permanent B P.C R) :
    ∃ a : Seal B J, Clear P.read (guards ρ a) := by
  cases h with
  | two hr =>
    obtain ⟨c,d,p,q,hp,hq,he⟩ := hr
    rw [hρ,hρ] at he
    exact ⟨.two p q c d hp hq,by simp [guards,he]⟩
  | self hi hw =>
    obtain ⟨c,d,he⟩ := hw
    rw [hρ,hρ] at he
    exact ⟨.self _ c d hi,by simp [guards,he]⟩
  | probe W D c hw hl ho he =>
    rw [hρ] at hl ho he
    obtain ⟨a,ha⟩ := tied hl ho
    obtain ⟨i,j,hi,hj,u,hu⟩ := witnessed ho he
    exact ⟨.locked W D c a i j u hw hi hj,clear_cons.mpr ⟨hu,ha⟩⟩

end Seal
end Rank2.Forest.Circuit
