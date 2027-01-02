import NR15.Tier.VbAcross
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}

open NR53.Skew NR53.Wedge NR53.Packing
open NR53.Phys.Bands.Level
variable {i k : Fin n} {d : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Bands.Key n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}


def point (X : Cabinet F) (j : Fin n) (u : Roll.Addr) :=
  u.1 = (Print.file X).1 ∨ ∃ i : Fin n, u.2.1 = i.val ∧ currentPin n X i = j

variable {u v : Roll.Addr} {C : Matrix (Fin n) (Fin n) F} {w : Fin n → Fin n → F}

theorem entry_at (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    (K : Grid F) (y : Fold.Full n X (Wave.survey X K))
    (s : Wire.Reader.Source X ρ C w) (l : point X j u) (r : point X j v) :
    entry (light x) (evidence x X K) (slab (Print.file X)) u v = Print.value (Print.file X) u v := by
  rw [entry,Print.value,show (slab (Print.file X)).1 = (Print.file X).1 from rfl]
  split
  · rfl
  next h =>
    split
    · rfl
    next t =>
      obtain ⟨i,b,q⟩ := l.resolve_left h
      obtain ⟨k,d,m⟩ := r.resolve_left t
      have w : Print.addRoot (Print.file X) u v = 0 := by
        rw [Print.addRoot]
        split
        · rw [b,d]
          exact s.model.clean i k (q.trans m.symm)
        rfl
      rw [Print.contact,inward,inward,exterior_at a c K y b d q m,w,add_zero]

theorem ordinary_at (a : Site x X ρ j f) {m : ℕ} (h : m < 2*Deal.pairs x) :
    point X j (Roll.ordinary (axisAt x m)) := by
  obtain ⟨i,u⟩ := (number x).surjective ⟨m,h⟩
  have t := a.address i
  rw [u] at t
  exact Or.inr ⟨_,t,a.member i⟩

theorem pin_at (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    {m : ℕ} (h : m < (slots x).1) :
    (slots x).2 m + 1 = (Print.file X).1 ∨
    ∃ i : Fin n, Print.pivot (Print.file X) ((slots x).2 m) = i.val ∧ currentPin n X i = j := by
  obtain ⟨e,w⟩ := a.listed.valid _ h
  by_cases b : (slots x).2 m + 1 = (Print.file X).1
  · exact Or.inl b
  have u : (Print.file X).1 = (Level.directory X).1 + 1 := rfl
  let q : Fold.Slot X := ⟨(slots x).2 m,by omega⟩
  have y : chosen x (Wave.queue X) (Wave.time q) = true := by
    rw [chosen,Wave.queue_time]
    exact w
  exact Or.inr ⟨hub c.sound q,rfl,(keyAt a c.sound q).mp y⟩

theorem arm_at (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    {m : ℕ} (h : m < (slots x).1) (b : Bool) :
    point X j (Print.arm (Print.file X) ((slots x).2 m) b) := by
  rcases pin_at a c h with y|⟨i,t,l⟩
  · rw [Print.arm,ite_eq_left y]
    exact Or.inl rfl
  rw [Print.arm]
  split
  · exact Or.inl rfl
  exact Or.inr ⟨i,t,l⟩

theorem name_at (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    {m : ℕ} (h : m < (slots x).1) (b : Bool) :
    point X j (Wire.Reader.name (Print.file X) b ((slots x).2 m)) := by
  rcases pin_at a c h with y|⟨i,t,l⟩
  · rw [Wire.Reader.name,ite_eq_left y]
    exact Or.inl rfl
  rw [Wire.Reader.name]
  split
  · exact Or.inl rfl
  exact Or.inr ⟨i,t,l⟩

end NR15.Tier.Deal.Mini
