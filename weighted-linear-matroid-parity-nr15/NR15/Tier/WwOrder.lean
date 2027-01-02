import NR15.Canopy.Select
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR15.Canopy
open scoped Classical
variable {n m s t k l i j a b c d r : ℕ} {e : Fin m ↪ Fin n}
  {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {R : ℕ → ℕ → Prop} {g h : Fin m}
set_option maxHeartbeats 900000

/-- Two postorders share all levels below every matched pair.
The input compares only along each axis. -/
structure Braid (L : ℕ → Set (Fin n)) (J : ℕ → Set (Fin m)) (s t : ℕ)
    (e : Fin m ↪ Fin n) (R : ℕ → ℕ → Prop) : Prop where
  old : Seq L 0 s
  fresh : Seq J 0 t
  valid : ∀ ⦃k l⦄, R k l → k < s ∧ l < t
  area : ∀ ⦃k l⦄, R k l → L k = e '' J l
  lower : ∀ ⦃k l⦄, R k l → ∀ g ∈ J l, ∀ a < k, e g ∈ L a → ∃ b < l, R a b
  other : ∀ ⦃k l⦄, R k l → ∀ g ∈ J l, ∀ b < l, g ∈ J b → ∃ a < k, R a b
  along : ∀ ⦃a b c d⦄, R a b → R c d → a < c → ∀ g ∈ J b, g ∈ J d → b < d
  order : ∀ ⦃k l⦄, R k l → StrictMonoOn e (J l)

namespace Braid
variable (v : Braid L J s t e R)
include v

theorem mem (w : R k l) : e g ∈ L k ↔ g ∈ J l := by
  rw [v.area w,Set.mem_image]
  exact ⟨fun ⟨_,d,q⟩ => e.injective q ▸ d, fun a => ⟨_,a,rfl⟩⟩

theorem before {i₀ : Fin n} (w : R k l) (x : g ∈ J l) (y : h ∈ J l)
    (u : Opposite L s (e g) (e h) i₀) :
    ∃ i, Opposite J t g h i ∧ i₀ = e i := by
  obtain ⟨a,b,c,d,f⟩ := u
  have p : a < k := lt_of_not_ge fun q =>
    d (v.old.nested (Nat.zero_le _) q b ((v.mem w).mpr x) c ((v.mem w).mpr y))
  obtain ⟨b,_,z⟩ := v.lower w g x a p c
  obtain ⟨i,j,rfl⟩ := (v.area z).subset f
  exact ⟨i,⟨b,(v.valid z).2,(v.mem z).mp c,mt (v.mem z).mpr d,j⟩,rfl⟩

theorem after {g₀ : Fin m} (w : R k l) (x : g ∈ J l) (y : h ∈ J l)
    (u : Opposite J t g h g₀) :
    Opposite L s (e g) (e h) (e g₀) ∧ g₀ ∈ J l := by
  obtain ⟨b,a,c,d,f⟩ := u
  have p : b < l := lt_of_not_ge fun q =>
    d (v.fresh.nested (Nat.zero_le _) q a x c y)
  obtain ⟨o,_,z⟩ := v.other w g x b p c
  exact ⟨⟨o,(v.valid z).1,(v.mem z).mpr c,mt (v.mem z).mp d,(v.mem z).mpr f⟩,
    v.fresh.nested (Nat.zero_le _) p.le (v.valid w).2 c x f⟩

theorem sequence (w : R k l) (u : R a b) (p : R c d)
    (q : a < c)
    (f : g ∈ J b) (h₁ : h ∈ J d) (x : g ∈ J l) (y : h ∈ J l) :
    b < d := by
  by_cases r : g ∈ J d
  · exact v.along u p q _ f r
  have j : h ∉ J b := fun t =>
    r ((v.mem p).mp (v.old.nested (Nat.zero_le _) q.le (v.valid p).1
      ((v.mem u).mpr t) ((v.mem p).mpr h₁) ((v.mem u).mpr f)))
  exact decide_first v.old v.fresh q (v.valid p).1 ((v.mem u).mpr f) ((v.mem p).mpr h₁)
    (mt (v.mem p).mp r) (v.valid u).2 (v.valid p).2 f h₁ j
    (fun _ => v.before w x y) (fun _ m => (v.after w y x m).1)
    (fun _ _ v₀ v₁ a => v.order w (v.after w x y v₀).2 (v.after w y x v₁).2 a)

end Braid
end NR15.Vote
