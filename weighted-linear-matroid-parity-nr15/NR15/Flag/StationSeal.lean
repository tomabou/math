import NR15.Flag.StationRead
/-! A local writeback preserves every trial outside the currently
changed names, including deferred side records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {row col : Ids} {G H : Grid F} {P : Bundle.Packet}

abbrev Sheet (F : Type) := Job F × Bundle.Packet
def painted (x : Sheet F) (H : Grid F) :=
  Tile.paste x.1.2.1.2 x.1.2.1.1 H (Tile.paste x.1.2.1.2 x.2.1 H x.1.2.2.2)
def commit (x : Sheet F) := painted x (update x.1)

theorem paid_paste {X : ι → (Ids × Ids) × Grid F × Grid F} {t : ι → ℝ}
    (b : Budget t) (h : ∀ i, (Tile.cells (X i).1.1 (X i).1.2:ℝ) ≤ t i) :
    Paid F X (fun i => Tile.paste (X i).1.1 (X i).1.2 (X i).2.1 (X i).2.2) t :=
  Tile.paid Fixed.var.fst.fst Fixed.var.fst.snd
    (show Fixed F (fun z : (((Ids × Ids) × Grid F × Grid F) × ℕ) × ℕ =>
      z.1.1.2.1 z.1.2 z.2) by circuit) Fixed.var.snd.snd b h

theorem paid_seal {U : ι → Sheet F} {t : ι → ℝ} (q : 0 < δ)
    (ok : ∀ i, Mix.internal δ (ask (U i).1) (t i))
    (extra : ∀ i, (Tile.cells (U i).1.2.1.2 (U i).2.1:ℝ) ≤ t i) :
    Paid F U (commit ∘ U) t := by
  have b : Budget t := by
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,w⟩ := (ok i).1
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans w.adequate
  have s := (Fixed.var (F:=F)).paid U b
  have f := s.fst.seq (paid_update q ok)
  have c := s.fst.snd.fst.snd
  have m := ((c.pair s.snd.fst).pair (f.pair s.fst.snd.snd.snd)).seq (paid_paste b extra)
  apply ((c.pair s.fst.snd.fst.fst).pair (f.pair m)).seq
  apply paid_paste b
  intro i
  obtain ⟨_,_,_,_,u,a,_,_,w⟩ := (ok i).1
  have p := w.grid q
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_add,← Nat.cast_mul] at p
  apply le_trans _ p
  apply Nat.cast_le.mpr
  rw [Tile.cells,Nat.mul_comm]
  exact Nat.mul_le_mul ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (Nat.le_add_left _ _)

theorem all_names (P : Bundle.Packet) : Tile.names P.1 = Bundle.pool P false := by
  ext i
  rw [Bundle.mem_pool]
  constructor
  · rintro h
    obtain ⟨k,y,rfl⟩ := mem_image.mp h
    exact ⟨k,mem_range.mp y,.inl rfl,rfl⟩
  rintro ⟨k,t,_,rfl⟩
  exact mem_image.mpr ⟨k,mem_range.mpr t,rfl⟩

theorem seal_at {x : Sheet F} :
    commit x i j = if i ∈ Tile.names x.1.2.1.2 ∧
      (j ∈ Tile.names x.1.2.1.1 ∨ j ∈ Bundle.pool x.2 false)
      then update x.1 i j else x.1.2.2.2 i j := by
  rw [commit,painted,Tile.value,Tile.value,all_names]
  split_ifs <;> tauto

end NR15.Flag.Aux.Station

