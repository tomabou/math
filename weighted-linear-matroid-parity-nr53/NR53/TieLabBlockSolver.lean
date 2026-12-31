import NR53.TieLabBlockRaw
import NR53.TieLabSparseCorrect

/-! Disjoint child components have independent raw restrictions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Retie
variable [NeZero n]
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}
variable {m : ℕ} [NeZero m] {e : Fin m ↪ Fin n}
  {k₀ j₀ : Fin m} {D₀ K₀ G₀ : Matrix (Fin m) (Fin m) F}
  {Q₀ R₀ : Form F (Fin m → F)}
  {T₀ T₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {η ζ : Spin.Structure (Fin m)}
variable {V₀ : Selection p} {τ₀ : Reprice.Task (↥V₀) m}
  {π₀ P₁ Q₁ σ₀ : Fin m → ℤ} {n₀ : ℕ} {κ₀ : Replace.Packet F}
  {Y₁ : FamilyOut F (Fin m)} {x₀ : Refill.File F}

theorem RawAt.split (h : RawAt (.merge α β) (A₀.trans A₁) J)
    (x : Spin A₀) (u : Confined A₀ α.zone) (v : Confined A₁ β.zone)
    (d : Disjoint α.zone β.zone) : RawAt α A₀ J ∧ RawAt β A₁ J := by
  constructor
  · intro i j t
    rw [h i j (.inl t),joint_form x u v d,Matrix.add_apply,add_eq_left]
    by_contra w
    exact Set.disjoint_left.mp d (Spin.Structure.member t).1 (localized v _ _ w).1
  intro i j t
  rw [h i j (.inr t),joint_form x u v d,Matrix.add_apply,add_eq_right]
  by_contra w
  exact Set.disjoint_left.mp d.symm (Spin.Structure.member t).1 (localized u _ _ w).1

theorem RawAt.sub (h : RawAt α A₀ J) (x : Entire e α) (t : Crop.Tracks e A₀ T₀) :
    J.submatrix e e = physical (form T₀) := by
  rw [← pull_full t]
  ext i j
  exact h _ _ (x.one _ (active e x.size i) _ (active e x.size j))

/-! All valid local traces determine one total output map, with a uniform paced execution. -/
section
open Gauge Observed Branched.Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {x : Sparse.Input F} {y : Sparse.Stage F} {init π' : Fin n → ℤ} {c b : ℕ}
  {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}

def Solves (solver : Sparse.Input F → Sparse.Stage F) :=
  ∀ ⦃m a : ℕ⦄ ⦃x : Sparse.Input F⦄ ⦃w : Sparse.Stage F⦄, Sparse.Trace m a x w → solver x = w

theorem solver_exists (v : Wide.Service issuer δ (Wide.price δ b) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) : ∃ solver : Sparse.Input F → Sparse.Stage F, Solves solver := by
  let I := {z : (ℕ × ℕ) × Sparse.Input F × Sparse.Stage F //
    Sparse.Trace z.1.1 z.1.2 z.2.1 z.2.2}
  obtain ⟨p,C,D,t⟩ := Sparse.loop (inputs:=fun i : I => i.val.2.1) (outs:=fun i => i.val.2.2)
    (n₀:=fun i => i.val.1.1) (a₀:=fun i => i.val.1.2) v d u (fun i => i.property)
  refine ⟨fun x => (p.run 0 x).val,?_⟩
  intro m a x w h
  let i : I := ⟨((m,a),x,w),h⟩
  exact (t i 0 _ (Nat.zero_le _) le_rfl).1

structure PieceIn (e : Fin m ↪ Fin n) (τ₀ : Reprice.Task (↥V₀) m)
    (κ : Replace.Packet F) (c : ℕ) (π σ init : Fin n → ℤ)
    (J : Matrix (Fin n) (Fin n) F) (x : Sparse.Input F) : Prop where
  area : Back.Clip e (orderTag n κ) (orderTag m x.file.tape) c
  rows : x.file.rows ≤ m
  cost : ∀ i, π (e i) = x.file.table.2 i.val
  toll : Tolls τ₀ (init ∘ e)
  same : Twins (Recording.label τ₀) (tones m x.file.rows)
  signs : σ ∘ e = tones m x.file.rows
  raise : ∀ i, π (e i) ≤ init (e i)
  extent : Sparse.Extent m x.file.rows x.1.1
  valid : Fast.Good x.file x.spans
  root : x.file.root = Sparse.canonical τ₀
  display : Sparse.Displays x.file.rows (J.submatrix e e) 0 x.1.2
  mates : Sparse.Adjacent τ₀ x.2.1
  next : x.2.2 = padAxes (init ∘ e) 0

/-! Cut an entire old top component from the common postorder file for the local trace. -/
theorem PieceIn.source (v : PieceIn e τ₀ κ c π σ init J x)
    (l : Placed a τ₀ e) (s : Entire e α) (o : x.file.count = α.nodes)
    (u : ∀ V, α.Closed (a.order V)) (raw : RawAt α A₀ J)
    (h : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀) (odd : ∀ i, σ i % 2 = 1) :
    ∃ η T₀, Fits e A₀ T₀ ∧
      Old.Source τ₀ x.file r₀ η (π ∘ e) (P ∘ e) (init ∘ e)
        (J.submatrix e e) (inward T₀) (mat T₀) := by
  have size : 0+α.nodes ≤ (orderTag m x.file.tape).count :=
    by rw [Nat.zero_add,← o];exact le_rfl
  obtain ⟨η,Y₁,T₀,t,k,_,r⟩ := v.area.apply h s.size.subset odd (Nat.add_zero _).symm size
  have z := h.taped.built
  have y := k.taped.built
  obtain ⟨f,m⟩ := entire s t
  refine ⟨η,T₀,⟨z.operator,s.size ▸ z.confined,y.operator,y.confined.one,r⟩,
    ?_,v.rows,v.cost,v.toll,v.same,v.display.cross,v.raise⟩
  rw [← v.signs,raw.sub s r]
  exact sole k f m ((l.closed t).mpr u) (o.trans t.nodes.symm)

theorem PieceIn.result (v : PieceIn e τ₀ κ c π σ init J x)
    (issuer : Issuer F) (q : Solves solver) (l : Placed a τ₀ e)
    (s : Entire e α) (o : x.file.count = α.nodes)
    (u : ∀ V, α.Closed (a.order V)) (raw : RawAt α A₀ J)
    (h : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀) (odd : ∀ i, σ i % 2 = 1) :
    Sparse.Trace m x.file.rows x (solver x) ∧
      ∃ η T₀, Fits e A₀ T₀ ∧
        Sparse.ValidOutput τ₀ x.file η (P ∘ e) (init ∘ e)
          (physical (form T₀)) (inward T₀) (mat T₀) (solver x) := by
  obtain ⟨η,T₀,w,y⟩ := v.source l s o u raw h odd
  obtain ⟨y,r,t⟩ := Sparse.rebuild issuer y v.extent v.valid v.root v.display v.mates
  have z : Sparse.problem x.file x.spans x.1.2 x.2.1 (init ∘ e) = x := by
    rw [Sparse.problem,← v.next]
  rw [z] at r
  rw [q r]
  rw [raw.sub s w.tracks] at t
  exact ⟨r,η,T₀,w,t⟩

end

end NR53.Repair.Actual.Forest
