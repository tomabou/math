import NR53.TieLabRetieValid
import NR53.RapidMove
import NR53.PrefixRefill
import NR53.BalanceArchive

/-! On a full local stack the postorder scanner obtains its hierarchy from the ordered physical state. Prefix fields suffice for all old sums. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}

structure Source (n a : ℕ) (z : Cabinet F) : Prop where
  size : z.1.1.1.1.1 = (n,a)
  rapid : Rapid.Good n (Roll.layer z)
  organized : Organized (rowBits n a) (Collect.extract (Roll.layer z))

theorem source (s : Stacked A z P₀)
    (m : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (t : ∀ i, TrueDepth (piles n z i))
    (o : Bands.Ordered n z)
    (u : ∀ i : Fin n, Pile.Sums i.val (piles n z i)) :
    Source n z.1.1.1.1.1.2 z := by
  let p := evalAt n z.1.1.1.2
  let s₀ := Front.paint n z.1.1
  let h := piles n z
  let g := Wedge.home A
  let Y := centers g Set.univ
  let T := fun k => P₀ (A.ofAxis k)
  have q : Roll.Shows (Roll.layer z) s₀ p h g := by
    refine ⟨s.root.data.length,?_,s.root.data.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
    intro i
    simp [s₀,Front.paint,side,small,Roll.layer]
    rfl
  have v (k) (r : k ∈ Y) : Shelf s₀ p h k (part g k) (T k) := by
    rw [segment _ r.2]
    have z₀ := s.saved (A.ofAxis k)
    rw [show A.hub (A.ofAxis k) = k from r.2] at z₀
    exact z₀
  refine ⟨Prod.ext s.root.data.length rfl,live_shelves (L:=Set.univ) (T:=T) m.chart t
    (fun _ => Iff.rfl) (fun _ a => (a trivial).elim) q v u,Set.univ,?_⟩
  refine Collect.trace (T:=T) (a:=g) (L:=Set.univ) t (fun _ => Iff.rfl) (fun _ a => (a trivial).elim)
    m.chart.fixed q v ?_
  intro k r
  rw [segment _ r.2]
  have a := (Bands.neat s.root.data).mp o (A.ofAxis k)
  rw [show A.hub (A.ofAxis k) = k from r.2] at a
  have b : side (small n z.1.1.1.1.1.2) = rowBits n z.1.1.1.1.1.2 := by
    ext i; simp [side,small,rowBits]
  rw [b] at a
  exact a

/-! The projected local input starts with valid cumulative cells. Reinstating logical matrix blocks leaves all those entries unchanged. -/
theorem after (s : Uncut.Extra.Prepared n z (grid,base))
    (e : Uncut.Completed J root z ans)
    (x : Uncut.thin z = localInput (emptyPage n a labels fees κ) c α l) :
    Source n a (conclude z) := by
  obtain ⟨U,H,i,D,R,P,A,b,C,M,t,_⟩ := s
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have j := Front.walk t
  have u : ∀ i : Fin n, Pile.Sums i.val (piles n (Uncut.thin z) i) := by
    rw [x]
    exact fun i => Refill.sums_towers (emptyPage n a labels fees κ) i.isLt
  have v := j.sums u
  have y : z.1.1.1.1.1.2 = a := congrArg (fun r : Cabinet F => r.1.1.1.1.1.2) x
  have q := (congrArg Prod.snd j.finished.2.2).trans y
  obtain ⟨_,_,_,_,_,_,_,_,s,m,_⟩ := e.table
  rw [← q]
  exact source s m e.height e.ordered v

theorem Source.padding (s : Source n a z) :
    Reduce.Peel.Padded n (Collect.extract (Roll.layer z)) :=
  Reduce.Peel.Padded.collect (t:=Collect.start (Roll.layer z))
    (fun j h => False.elim (Nat.not_lt_zero j h)) (Roll.layer z) s.rapid.size _

theorem thin_slice (u : Pile F) (k : ℕ) :
    Pile.sliceAt (Uncut.thinPile u) k = Uncut.thinPile (Pile.sliceAt u k) := by
  cases k <;> rfl

theorem thin_probe (u : Pile F) : Balance.probe (Uncut.thinPile u) = Balance.probe u := by
  funext s
  have h : Balance.mark (Uncut.thinPile u) s = Balance.mark u s := by
    funext k
    rw [Balance.mark,Balance.age,thin_slice]
    rfl
  rw [Balance.probe,Balance.index,h,thin_slice]
  rfl

theorem Source.usage (s : Source n a z)
    (r : Reduce.Peel.Trace n (Collect.extract (Roll.layer z)) κ) :
    Balance.Uses n κ (Uncut.thin z).2 := by
  obtain ⟨xs,v,w⟩ := Balance.keep s.rapid s.organized r
  refine ⟨xs,v,?_⟩
  intro i
  change Balance.Fits i (Balance.probe (Uncut.thinPile _)) _ _
  rw [thin_probe]
  exact w i

theorem Source.compact (s : Source n a z)
    (r : Reduce.Peel.Trace n (Collect.extract (Roll.layer z)) κ) :
    Bands.Compact n (Retie.lit n a) κ := by
  obtain ⟨S,xs,b,u⟩ := s.organized
  rw [Bands.Compact,Retie.lit_bits]
  exact ⟨S,u.filtered b r⟩

end NR53.Repair.Actual.Observed
