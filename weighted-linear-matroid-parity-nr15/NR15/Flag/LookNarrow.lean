import NR15.Flag.LookDepth
import NR15.Flag.VirtualPassage
import NR15.Flag.VirtualConfig
import NR15.Flag.ChimePush
import NR15.Stairs.Birth
import NR15.Root.MdFolioQualify
import NR15.Blank.Depth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}


open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Root.Cargo.Insert NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Weave NR15.Root.Slice
variable {G : Finset ℕ} {focus : Lens F} {size : Size}

theorem Usable.patched_low (us : Usable h c (i+1) old) (h₀ : h.Valid)
    (st : Stowed old h.N h.H h.a h.b m) (q : i < h.d)
    (w : Scheme J old.z old.shape old.owner (h.height i + 1)) :
    Low h.N h.H (h.far (i+1)+1) (patched old _ w).shape (patched old _ w).chart
      (patched old _ w).bits (h.depth (i+1)) :=
  (w.passage h.N h.H h.a st.ok st.strong).low us.low (by have := h.sizes (i:=i+1) q;omega)
    (by have := h₀.next i;unfold Pitch.depth;omega)

theorem Usable.narrow (us : i < h.d →
      Low h.N h.H (h.far (i+1)+1) z.shape z.chart z.bits (h.depth (i+1)))
    (w : Lens.Ready focus size hot.shape z.shape G z.owner z.fees z.endFee z.offer z.op)
    (cc : cold.chart = focus.coldTape size) (cv : z.chart = focus.tape)
    (bu : cold.bits = focus.tone n) (bv : z.bits = focus.tone n)
    (st : Stowed cold h.N h.H h.a h.b m) : Narrow h i cold := by
  intro q j
  have l := us q j
  have u : h.far (i+1)+1 ≤ h.b := by have := h.sizes (i:=i+1) q;omega
  refine (slot_count (w:=charged h.N h.H (h.far (i+1)+1) cold.bits ∅) (χ:=cold.bits)
    st.bound.pos ?_).trans ?_
  · exact fun _ _ a => charged_mono u (Set.Subset.refl _) (charged_marked.mpr (.inl a))
  have m : amount n cold.chart cold.bits (charged h.N h.H (h.far (i+1)+1) cold.bits ∅) j ≤
      amount n z.chart z.bits (charged h.N h.H (h.far (i+1)+1) z.bits ∅) j := by
    rw [cc,cv,bu,bv,divide w]
    exact Nat.le_add_left _ _
  split at l
  · exact m.trans (time_le.trans l)
  exact m.trans l

end NR15.Stairs

