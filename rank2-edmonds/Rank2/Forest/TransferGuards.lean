import Rank2.Forest.Board

/-!
# Invariance of retained tests under adding probe columns
All rank and locked witnesses in persistent memory refer to actual
columns. They therefore retain their original meaning if the current
probe is replaced.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {m : ℕ} {J K U V T X : Type} [Field K]
    {P : Palette m U T K} {Q : Palette m V X K}
    {c : U} {d : V} {i j : Fin m} {B : Support m} {D : Tree B}

theorem same_cable {a : Fin m → Fin 2} (hC : P.C = Q.C) (hc : probe P c = probe Q d)
    (h : Clear P.read (tie D c a)) : Clear Q.read (tie D d a) := by
  obtain ⟨h₁,h₂⟩ := tie_iff.mp h
  rw [hC,hc] at h₂
  apply tie_iff.mpr
  refine ⟨fun i hi => ?_,h₂⟩
  exact (show P.R (i,a i) c = Q.R (i,a i) d from
    congrArg (fun r : Right m K => r (i,a i) ()) hc) ▸ h₁ i hi

theorem same_outer {e : U} {f : V} (hC : P.C = Q.C)
    (hc : probe P c = probe Q d) (he : probe P e = probe Q f) (mode : Bool) :
    (outward c e i j mode).value P.read = (outward d f i j mode).value Q.read := by
  cases mode <;> simp only [outward_a,outward_b,hC,hc,he]

theorem Seal.transfer {ρ : J → U} {σ : J → V} (hC : P.C = Q.C)
    (hc : ∀ j, probe P (ρ j) = probe Q (σ j)) {s : Seal B J}
    (h : Clear P.read (s.guards ρ)) : Clear Q.read (s.guards σ) := by
  cases s with
  | two p q i j _ _ =>
    simpa only [guards,clear_cons,clear_nil,and_true,Test.value_single,minor_value,hc] using h
  | self i c d _ =>
    simpa only [guards,clear_cons,clear_nil,and_true,Test.value_single,outward_a,hC,hc] using h
  | locked W T j a i k u hw hi hk =>
    rw [guards,clear_cons] at h ⊢
    have ht := same_cable hC (hc j) h.2
    refine ⟨?_,ht⟩
    apply (bad_iff _ _ (tie_safe ht).2 hi hk).mpr
    have hq := (bad_iff _ _ (tie_safe h.2).2 hi hk).mp h.1
    rwa [hC,hc] at hq

end Rank2.Forest.Circuit

namespace Rank2.Forest.Stamp
open Internal Circuit Duo
variable {m p : ℕ} {K : Type} [Field K] {B D : Support m}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}

def guards : Stamp D B (Fin p) → List (Test (Key m (Channel p) Unit))
  | .free => []
  | .inner s => s.guards .inl
  | .outer i j c d mode _ _ _ => [.single (outward (.inl c) (.inl d) i j mode)]

theorem valid_iff (s : Stamp D B (Fin p)) :
    Clear (Board.place C R v u).read s.guards ↔ Valid C R s := by
  cases s with
  | free => simp [guards,Valid]
  | inner s =>
    rw [guards,Valid]
    exact ⟨Seal.transfer (P := Board.place C R v u) (Q := core C R)
      (ρ := .inl) (σ := id) (s := s) rfl (fun _ => rfl),
      Seal.transfer (P := core C R) (Q := Board.place C R v u)
        (ρ := id) (σ := .inl) (s := s) rfl (fun _ => rfl)⟩
  | outer i j c d mode _ _ _ =>
    simp only [guards,clear_cons,Test.value_single,Circuit.clear_nil,and_true,Valid]
    rw [same_outer (P := Board.place C R v u) (c := .inl c) (e := .inl d) (Q := core C R) (d := c) (f := d) rfl rfl rfl]

theorem size (s : Stamp D B (Fin p)) : weight s.guards ≤ 24234 * count B := by
  cases s with
  | free => simp [guards]
  | inner s => exact Seal.guards_weight s
  | outer i j c d mode hi _ _ =>
    rw [guards,weight_cons,weight_nil,Test.weight_single]
    have h := outward_weight (T := Unit) (J := Channel p) (i := i) (j := j)
      (c := .inl c) (d := .inl d) mode
    have := Seal.pos hi
    omega

end Rank2.Forest.Stamp
