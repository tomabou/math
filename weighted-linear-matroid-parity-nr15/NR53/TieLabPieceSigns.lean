import NR53.TieLabPieceCopy

/-! Every closed subforest containing one real leg contains the other leg of the same pair. -/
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
open Gauge Observed Branched.Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {x : Sparse.Input F} {y : Sparse.Stage F} {init π' : Fin n → ℤ} {c b : ℕ}
  {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
open Phys.Reader.Collect.ByOwner
variable {op op' : Sparse.Diagonal F} {κ' : Replace.Packet F} {d k₁ k₂ l o : ℕ}
  {P' Q' σ' : Fin n → ℤ} {P₁' : FamilyOut F (Fin n)}

theorem leg_test (a : Layout p S n) (i : Fin p) (k : Fin n) :
    k ∈ a.order {i} ↔ k = a.leg (i,false) ∨ k = a.leg (i,true) := by
  rw [a.real]
  constructor
  · rintro ⟨j,m,b,f⟩
    rw [mem_singleton.mp m] at f
    cases b
    · exact Or.inl f
    exact Or.inr f
  rintro (e|e)
  · exact ⟨i,mem_singleton_self _,false,e⟩
  exact ⟨i,mem_singleton_self _,true,e⟩

theorem paired (u : Built r₀ α π P σ P₀ A₀) (f : ∀ V, α.Closed (a.order V))
    (k : Fin p) : a.leg (k,false) ∈ α.zone ↔ a.leg (k,true) ∈ α.zone := by
  induction u with
  | void => rfl
  | @pair i j _ _ _ d _ _ =>
    have h : (j ∈ a.order {k} ↔ i ∈ a.order {k}) := f _
    rw [leg_test,leg_test] at h
    simp only [Spin.Structure.zone,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro (rfl|rfl)
      · exact Or.inr ((h.mp (.inl rfl)).resolve_left d).symm
      exact Or.inl ((h.mpr (.inl rfl)).resolve_left d.symm).symm
    rintro (rfl|rfl)
    · exact Or.inr ((h.mp (.inr rfl)).resolve_right d).symm
    exact Or.inl ((h.mpr (.inr rfl)).resolve_right d.symm).symm
  | merge _ _ _ x y => exact or_congr (x fun V => (f V).1) (y fun V => (f V).2)
  | raise _ _ _ _ _ _ _ _ _ p => exact p f
  | adjust _ _ _ p => exact p f

theorem assigned_no_change (u : Built r₀ α π P σ P₀ A₀) (f : ∀ V, α.Closed (a.order V))
    (t : ∀ i ∈ α.zone, π' i = init i) : Assigned a α.zone init π' := by
  intro k h
  rw [t _ h,t _ ((paired u f k).mp h)]

/-! Unobserved components are copied. A bare real pair can accept larger leaf charges directly. -/
theorem Record.pass (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀)
    (f : ∀ V, α.Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1)
    (v : Copies n κ c κ' d α.nodes)
    (t : ∀ i ∈ α.zone, π' i = init i) (y : ∀ i ∈ α.zone, π i = init i)
    (g : ∀ i ∈ α.zone, op i.val = (i.val,1,0)) :
    Record a α A₀ P σ init κ c π' κ' d α.nodes op := by
  have x := u.taped.built
  refine ⟨assigned_no_change x f t,?_,α,P₀,A₀,P,1,1,_,
    .adjust (v.keep u) odd ?_,.still a σ x.operator x.confined (fun _ _ => rfl),rfl,f,
    fun i b => .self (g i b)⟩
  · intro i b
    simp [v.equal i,t i b]
  exact fun i b => ⟨(y i b).trans (t i b).symm,rfl,rfl⟩

theorem Shifted.rise (a : Layout p S n) (σ : Fin n → ℤ) (u : Spin A₀)
    (v : Confined A₀ α.zone) (e : ∀ i ∈ α.zone, P i ≤ Q i) :
    Shifted a α α P Q σ A₀ A₀ 1 1 (matrixForm Alt.zero) := by
  have h := Shifted.still (P:=P) a σ u v (fun _ _ => rfl)
  refine {h with move := {h.move with price := ?_},legal := ?_}
  · intro i t j b
    exact (h.move.price i t j b).trans (e i t)
  intro i j t
  rw [matrix_at] at t
  exact (t rfl).elim

theorem Record.bare (z : i ≠ j) (h : ∀ k ∈ ({j,i} : Set (Fin n)), π k = P k)
    (f : ∀ V, (Spin.Structure.pair j i).Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1)
    (t : ∀ k ∈ ({j,i} : Set (Fin n)), π' k = init k)
    (r : ∀ k ∈ ({j,i} : Set (Fin n)), π k ≤ init k)
    (g : ∀ k ∈ ({j,i} : Set (Fin n)), op k.val = (k.val,1,0)) :
    Record a (.pair j i) (LinearEquiv.refl _ _) P σ init κ c π' κ' d 0 op := by
  have x := Built.pair (r:=true) (F:=F) z h odd
  refine ⟨assigned_no_change x f t,?_,.pair j i,_,_,π',1,1,_,
    .pair z (fun _ _ => rfl) odd,.rise a σ x.operator x.confined ?_,rfl,f,
    fun k b => .self (g k b)⟩
  · exact fun k b => by simp [duration,Spin.Structure.nodes,t _ b]
  exact fun k b => by rw [t _ b,← h _ b];exact r _ b

/-! Identify all outermost trees and their exact intervals in the original postorder. -/
section
variable {f : ℕ → ℕ} {z : ℤ}
  {X₀ X₁ : Tableau F} {side : Fin n → Bool}

section

inductive Root : Spin.Structure (Fin n) → ℕ → Spin.Structure (Fin n) → ℕ → Prop
  | pair {i j : Fin n} {c : ℕ} : Root (.pair i j) c (.pair i j) c
  | stem {α : Spin.Structure (Fin n)} {z : ℤ} {c : ℕ} :
      Root (.stretchBy z α) c (.stretchBy z α) c
  | left {α β γ : Spin.Structure (Fin n)} {c b : ℕ} : Root α c γ b → Root (.merge α β) c γ b
  | right {α β γ : Spin.Structure (Fin n)} {c b : ℕ} :
      Root β (c+α.nodes) γ b → Root (.merge α β) c γ b

namespace Root
variable (t : Root α c γ b)
include t

theorem sub : γ.zone ⊆ α.zone := by
  induction t with
  | pair | stem => exact Set.Subset.rfl
  | left _ g => exact g.trans Set.subset_union_left
  | right _ g => exact g.trans Set.subset_union_right

theorem one (i : Fin n) (v : i ∈ γ.zone) (j : Fin n) (w : j ∈ γ.zone) :
    α.together i j := by
  induction t with
  | pair | stem => exact ⟨v,w⟩
  | left _ g => exact Or.inl (g v w)
  | right _ g => exact Or.inr (g v w)

theorem limits : c ≤ b ∧ b+γ.nodes ≤ c+α.nodes := by
  induction t with
  | pair | stem => exact ⟨le_rfl,le_rfl⟩
  | left _ g | right _ g => rw [Spin.Structure.nodes];omega

theorem close (l : ∀ V, α.Closed (a.order V)) : ∀ V, γ.Closed (a.order V) := by
  induction t with
  | pair | stem => exact l
  | left _ g => exact g (fun V => (l V).1)
  | right _ g => exact g (fun V => (l V).2)

theorem kept (u : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀) (v : RawAt α A₀ J) :
    ∃ T B, Kept (orderTag n κ).Known r₀ b γ π P σ T B ∧ RawAt γ B J := by
  induction u with
  | void => cases t
  | pair i j k => cases t; exact ⟨_,_,.pair i j k,v⟩
  | raise y i j k m l x r s a g =>
    cases t;exact ⟨_,_,.raise y i j k m l x r s a g,v⟩
  | merge x y d i j =>
    have b := v.split x.taped.built.operator x.taped.built.confined y.taped.built.confined d
    cases t with
    | left h => exact i h b.1
    | right h => exact j h b.2
  | adjust _ o f g =>
    obtain ⟨T,B,w,z⟩ := g t v
    exact ⟨T,B,.adjust w o (fun _ m => f _ (t.sub m)),z⟩

end Root

end

/-! Specify the three possible outputs on one root and their changes under extension of the ambient prices. -/
def offsetSize (f : ℕ → ℕ) (c : ℕ) (α : Spin.Structure (Fin n)) :=
  f (c+α.nodes)-f c

def Resolved (a : Layout p S n) (solver : Sparse.Input F → Sparse.Stage F)
    (κ : Replace.Packet F) (J : Matrix (Fin n) (Fin n) F) (π σ init π' : Fin n → ℤ)
    (κ' : Replace.Packet F) (op : Sparse.Diagonal F) (f : ℕ → ℕ)
    (α : Spin.Structure (Fin n)) (c : ℕ) :=
  ∃ (V₀ : Selection p) (m : ℕ) (_ : NeZero m) (e : Fin m ↪ Fin n)
      (τ₀ : Reprice.Task (↥V₀) m) (x : Sparse.Input F),
    Placed a τ₀ e ∧ Entire e α ∧ x.file.count = α.nodes ∧
    PieceIn e τ₀ κ c π σ init J x ∧ Saved e (solver x) π' κ' (f c) op ∧
    (page (solver x)).count = offsetSize f c α

def Ticket (a : Layout p S n) (solver : Sparse.Input F → Sparse.Stage F)
    (κ : Replace.Packet F) (J : Matrix (Fin n) (Fin n) F) (π σ init π' : Fin n → ℤ)
    (κ' : Replace.Packet F) (op : Sparse.Diagonal F) (f : ℕ → ℕ)
    (α : Spin.Structure (Fin n)) (c : ℕ) : Prop :=
  if α.nodes = 0 then
    ∀ i ∈ α.zone, π' i = init i ∧ op i.val = (i.val,1,0)
  else
    ((∀ i ∈ α.zone, π' i = init i ∧ π i = init i ∧ op i.val = (i.val,1,0)) ∧
      Copies n κ c κ' (f c) α.nodes ∧ offsetSize f c α = α.nodes) ∨
    Resolved a solver κ J π σ init π' κ' op f α c

def Partitioned (a : Layout p S n) (solver : Sparse.Input F → Sparse.Stage F)
    (κ : Replace.Packet F) (J : Matrix (Fin n) (Fin n) F) (π σ init π' : Fin n → ℤ)
    (κ' : Replace.Packet F) (op : Sparse.Diagonal F) (f : ℕ → ℕ)
    (α : Spin.Structure (Fin n)) (c : ℕ) :=
  ∀ γ b, Root α c γ b → Ticket a solver κ J π σ init π' κ' op f γ b

theorem Ticket.change (h : Ticket a solver κ J π σ init π' κ' op f α c)
    (w : ∀ i ∈ α.zone, P i = π i ∧ σ' i = σ i) :
    Ticket a solver κ J P σ' init π' κ' op f α c := by
  unfold Ticket at h ⊢
  split
  next b => rw [ite_eq_left b] at h;exact h
  next b =>
    rw [ite_eq_right b] at h
    rcases h with ⟨g,v,y⟩|⟨V₀,m,t,e,τ₀,x,z,s,r,u,q,k⟩
    · exact Or.inl ⟨fun i l => ⟨(g i l).1,(w i l).1.trans (g i l).2.1,(g i l).2.2⟩,v,y⟩
    have a (i : Fin m) := w _ (active e s.size i)
    refine Or.inr ⟨V₀,m,t,e,τ₀,x,z,s,r,?_,q,k⟩
    exact {u with
        cost := fun i => (a i).1.trans (u.cost i),
        signs := (show σ' ∘ e = σ ∘ e from funext fun i => (a i).2).trans u.signs,
        raise := fun i => (a i).1.le.trans (u.raise i)}

/-! Combine local certificates across all original real roots without changing their order. -/
theorem Ticket.update (t : Ticket a solver κ J π σ init π' κ' op f α c)
    (issuer : Issuer F) (q : Solves solver) (b : α.nodes ≠ 0)
    (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀) (v : RawAt α A₀ J)
    (l : ∀ V, α.Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1) :
    Record a α A₀ P σ init κ c π' κ' (f c) (offsetSize f c α) op := by
  rw [Ticket,ite_eq_right b] at t
  rcases t with ⟨g,h,y⟩|⟨V₀,m,b,e,τ₀,x,z,s,r,w,j,k⟩
  · rw [y]
    exact .pass u l odd h (fun i b => (g i b).1) (fun i b => (g i b).2.1)
      (fun i b => (g i b).2.2)
  obtain ⟨_,η,T₀,i,p⟩ := w.result issuer q z s r l v u odd
  rw [← k]
  exact w.store j z s r i p odd

theorem offset_merge (f : ℕ → ℕ) (m : Monotone f)
    (α β : Spin.Structure (Fin n)) (c : ℕ) :
    f c + offsetSize f c α = f (c+α.nodes) ∧
      offsetSize f c (.merge α β) = offsetSize f c α + offsetSize f (c+α.nodes) β := by
  have x := m (Nat.le_add_right c α.nodes)
  have y := m (Nat.le_add_right (c+α.nodes) β.nodes)
  unfold offsetSize
  rw [Spin.Structure.nodes,← Nat.add_assoc c];omega

theorem combine_records
    (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀)
    (x : Record a α A₀ P σ init κ c π' κ' (f c) (offsetSize f c α) op)
    (h : Kept (orderTag n κ).Known true (c+α.nodes) β π P σ P₁' A₁)
    (y : Record a β A₁ P σ init κ (c+α.nodes) π' κ' (f (c+α.nodes))
      (offsetSize f (c+α.nodes) β) op)
    (e : Disjoint α.zone β.zone) (odd : ∀ i, σ i % 2 = 1) (m : Monotone f) :
    Record a (.merge α β) (A₀.trans A₁) P σ init κ c π' κ'
      (f c) (offsetSize f c (.merge α β)) op := by
  obtain ⟨i,j⟩ := offset_merge f m α β c
  rw [j]
  refine x.merge ?_ u h e odd
  rw [i];exact y

/-! Induction over a clean archive of the original forest, including all ambient price adjustments. -/
set_option maxHeartbeats 820000 in
theorem Partitioned.record (g : Partitioned a solver κ J π σ init π' κ' op f α c)
    (issuer : Issuer F) (q : Solves solver) (m : Monotone f)
    (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀) (v : RawAt α A₀ J)
    (l : ∀ V, α.Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1)
    (rise : ∀ i ∈ α.zone, π i ≤ init i) :
    Record a α A₀ P σ init κ c π' κ' (f c) (offsetSize f c α) op := by
  induction u with
  | @void c π P σ =>
    have z : offsetSize f c (Spin.Structure.void (I:=Fin n)) = 0 := by
      simp [offsetSize,Spin.Structure.nodes]
    rw [z]
    exact .pass (π:=π) .void l odd (fun _ h => False.elim (Nat.not_lt_zero _ h))
      (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
  | @pair c i j π P σ b y o =>
    have t := g _ _ .pair
    rw [Ticket,ite_eq_left (show (Spin.Structure.pair j i).nodes = 0 from rfl)] at t
    simp only [offsetSize,Spin.Structure.nodes,Nat.add_zero,Nat.sub_self]
    exact .bare b y l o (fun k s => (t k s).1) rise (fun k s => (t k s).2)
  | @merge c α β π P σ _ _ _ _ x y d i j =>
    have b := v.split x.taped.built.operator x.taped.built.confined y.taped.built.confined d
    refine combine_records x ?_ y ?_ d odd m
    · exact i (fun _ _ h => g _ _ h.left) b.1 (fun V => (l V).1) odd
        (fun i r => rise i (.inl r))
    exact j (fun _ _ h => g _ _ h.right) b.2 (fun V => (l V).2) odd
      (fun i r => rise i (.inr r))
  | raise y i j k l₀ m₀ x r s a h _ =>
    exact (g _ _ .stem).update issuer q (Nat.succ_ne_zero _)
      (.raise y i j k l₀ m₀ x r s a h) v l odd
  | adjust _ o w i =>
    refine Record.replace (i ?_ v l o ?_) o (fun i b => (w i b).2)
    · intro γ b h
      exact (g _ _ h).change (fun i y => ⟨(w i (h.sub y)).1,(w i (h.sub y)).2.2⟩)
    exact fun j t => (w j t).1.le.trans (rise _ t)

/-! Closedness and alignment recover the grading invariant of every rebuilt original pair. -/
theorem Twin_at (s : Twin a σ) (k : Fin p) (b d : Bool) :
    σ (a.leg (k,b)) = σ (a.leg (k,d)) := by
  cases b <;> cases d
  · rfl
  · exact s k
  · exact (s k).symm
  rfl

theorem graded (s : Twin a (Branched.signs side)) (v : BasisMove a G)
    (u : Graded J side Bool.not) : Graded (transport G J) side Bool.not := by
  have e (i j) (nz : G i j ≠ 0) : side i = side j := by
    rcases v.group _ _ nz with rfl|⟨k,b,c,rfl,rfl⟩
    · rfl
    have t := Twin_at s k b c
    cases h : side (a.leg (k,b)) <;> cases g : side (a.leg (k,c)) <;>
      simp [Branched.signs,h,g] at t ⊢
  intro i j b
  obtain ⟨k,l,y,z,r⟩ := transport_trace b
  rw [e _ _ y,e _ _ z]
  exact u k l r

theorem uniform (s : Twin a σ) (v : α.zone ⊆ Set.range a.leg)
    (c : ∀ V, α.Closed (a.order V)) : α.uniform σ := by
  induction α with
  | void => trivial
  | pair i j =>
    obtain ⟨⟨k,b⟩,rfl⟩ := v (.inl rfl)
    have z := (show a.leg (k,b) ∈ a.order {k} ↔ j ∈ a.order {k} from c _)
    rw [leg_test,leg_test] at z
    rcases z.mp (by cases b <;> simp) with rfl|rfl
    · exact Twin_at s k b false
    exact Twin_at s k b true
  | merge _ _ x y =>
    exact ⟨x (Set.subset_union_left.trans v) (fun i => (c i).1),
      y (Set.subset_union_right.trans v) (fun i => (c i).2)⟩
  | stretchBy _ _ x => exact x v c

theorem charged (t : Rates a U w L init) (d : Aligned a α) (x : Assigned a α.zone init π')
    (y : ∀ i ∉ α.zone, π' i = init i) : Rates a U w L π' := by
  rw [d.zone] at x y
  refine ⟨fun i => (x i ⟨_,rfl⟩).trans (t.pair i),?_⟩
  intro j
  rw [y _ (by rintro ⟨i,h⟩;exact a.apart i j h)]
  exact t.solo j

end

end NR53.Repair.Actual.Forest
