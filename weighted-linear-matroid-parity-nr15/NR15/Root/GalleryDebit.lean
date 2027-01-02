import NR15.Root.GalleryForce

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Display
variable {F : Type} [Field F] [DecidableEq F]
    {B C Q : Gate.Board} {D D' : Port.Factors F}
    {X Y : Columns F} {a b : Col F} {A A' : Cards F}
    {E P : Finset ℕ} {t : ℕ} {z : Rotor F} {mask : Mem Bool}

theorem debit (x : Future B A C A' t)
    (u : Gate.Moves (Gate.keep C mask) D (steer z) D' a b P E X Y)
    (v : Gate.rows (steer z) ⊆ Gate.rows B)
    (r : z.1.1.1 = Gate.keep C mask) (f : ∀ i ∈ Gate.cols (Gate.keep C mask),
      Gate.family (Gate.keep C mask) i ≤ i) :
    charge (steer z) ≤ charge B := by
  have low : Gate.sources (steer z) = Gate.sources B := u.cut.trans x.cut
  unfold charge
  apply Nat.add_le_add <;> apply card_le_card
  · intro i d
    obtain ⟨l,h⟩ := row.mp d
    refine row.mpr ⟨v l,?_⟩
    rw [u.output _ l] at h
    change Gate.hue C i = true at h
    rwa [Gate.hue,x.names _ (v l)] at h
  intro j d
  obtain ⟨i,h,y,rfl⟩ := reserve.mp d
  have l := Gate.sub _ h
  have k : Gate.family (steer z) i = Gate.family C i :=
    (route_names l).2.2.1.trans (by rw [r];rfl)
  have p : i ∈ Gate.cols B := Gate.col.mpr ⟨v l,by rw [←low];exact (Gate.col.mp h).2⟩
  rw [k,x.family _ (v l)] at y ⊢
  refine reserve.mpr ⟨i,p,?_,rfl⟩
  by_cases c : i ∈ E
  · have t : i ∈ Gate.cols (Gate.keep C mask) :=
      Gate.col.mpr ⟨(mem_sdiff.mp (u.sub l)).1,by rw [←u.cut];exact (Gate.col.mp h).2⟩
    obtain ⟨k,g,lt,eq,_⟩ := u.switched.change i t c
    right
    rw [←x.family _ (v l)]
    exact ne_of_lt ((show Gate.family C i ≤ k from by have x₀ := f k (mem_inter.mp g).2;rw [eq] at x₀;exact x₀).trans_lt lt)
  refine y.imp ?_ id
  exact fun a => (show Gate.ink C i = Gate.ink B i by
    rw [Gate.ink,x.names _ (v l)];rfl).symm.trans ((u.input _ h c).symm.trans a)

theorem debit_keep (g : Gate.Settled B D mask) : charge (Gate.keep B mask) ≤ charge B := by
  apply Nat.add_le_add <;> apply card_le_card
  · exact fun _ d => row.mpr ⟨g.mem (row.mp d).1,(row.mp d).2⟩
  intro j d
  obtain ⟨i,h,y,rfl⟩ := reserve.mp d
  exact reserve.mpr ⟨i,Gate.col.mpr ⟨g.mem (Gate.sub _ h),(Gate.col.mp h).2⟩,y,rfl⟩

end NR15.Root.Cargo
