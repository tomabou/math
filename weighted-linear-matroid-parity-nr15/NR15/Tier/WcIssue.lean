import NR15.Tier.WcCopy
import NR15.Tier.WcMerge
import NR15.Tier.WcLocal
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
variable {f : ℕ → ℕ} {z : ℤ}

variable {R₀' : Fin n → ℤ} {budget : Fin n → ℤ} {cost : ℤ}
open NR15.Small.Screen.Dual.Terminal NR15.Radius


theorem combine_wide
    (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀)
    (x : Recorded budget a α A₀ P σ init κ c π' κ' (f c) (offsetSize f c α) op)
    (h : Kept (orderTag n κ).Known true (c+α.nodes) β π P σ P₁' A₁)
    (y : Recorded budget a β A₁ P σ init κ (c+α.nodes) π' κ' (f (c+α.nodes))
      (offsetSize f (c+α.nodes) β) op)
    (e : Disjoint α.zone β.zone) (odd : ∀ i, σ i % 2 = 1) (m : Monotone f) :
    Recorded budget a (.merge α β) (A₀.trans A₁) P σ init κ c π' κ'
      (f c) (offsetSize f c (.merge α β)) op := by
  obtain ⟨i,j⟩ := offset_merge f m α β c
  rw [j]
  refine x.merge ?_ u h e odd
  rw [i];exact y



theorem Ticket.window_update (t : Ticket a solver κ J π σ init π' κ' op f α c)
    (lim : Quota α budget π init) (q : HotSolves solver) (b : α.nodes ≠ 0)
    (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀) (v : RawAt α A₀ J)
    (l : ∀ V, α.Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1) :
    Recorded budget a α A₀ P σ init κ c π' κ' (f c) (offsetSize f c α) op := by
  rw [Ticket,ite_eq_right b] at t
  rcases t with ⟨g,h,y⟩|⟨V₀,m,b,e,τ₀,x,z,s,r,w,j,k⟩
  · rw [y]
    exact .pass lim u l odd h (fun i b => (g i b).1) (fun i b => (g i b).2.1)
      (fun i b => (g i b).2.2)
  obtain ⟨η,T₀,i,p⟩ := w.hot_window lim q z s r l v u odd
  rw [← k]
  exact w.record_window j z s r i p (lim.limit s _) odd

set_option maxHeartbeats 820000 in
theorem Partitioned.window_record (g : Partitioned a solver κ J π σ init π' κ' op f α c)
    (lim : Quota α budget π init) (q : HotSolves solver) (m : Monotone f)
    (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀) (v : RawAt α A₀ J)
    (l : ∀ V, α.Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1)
    (rise : ∀ i ∈ α.zone, π i ≤ init i) :
    Recorded budget a α A₀ P σ init κ c π' κ' (f c) (offsetSize f c α) op := by
  induction u with
  | @void c π P σ =>
    have z : offsetSize f c (Spin.Structure.void (I:=Fin n)) = 0 := by
      simp [offsetSize,Spin.Structure.nodes]
    rw [z]
    exact .pass (π:=π) lim .void l odd (fun _ h => False.elim (Nat.not_lt_zero _ h))
      (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
  | @pair c i j π P σ b y o =>
    have t := g _ _ .pair
    rw [Ticket,ite_eq_left (show (Spin.Structure.pair j i).nodes = 0 from rfl)] at t
    simp only [offsetSize,Spin.Structure.nodes,Nat.add_zero,Nat.sub_self]
    exact .bare b lim y l o (fun k s => (t k s).1) rise (fun k s => (t k s).2)
  | @merge c α β π P σ _ _ _ _ x y d i j =>
    have b := v.split x.taped.built.operator x.taped.built.confined y.taped.built.confined d
    refine combine_wide x ?_ y ?_ d odd m
    · exact i (fun _ _ h => g _ _ h.left) (lim.take Set.subset_union_left (fun _ _ => Or.inl) (fun _ _ => rfl)) b.1 (fun V => (l V).1) odd
        (fun i r => rise i (.inl r))
    exact j (fun _ _ h => g _ _ h.right) (lim.take Set.subset_union_right (fun _ _ => Or.inr) (fun _ _ => rfl)) b.2 (fun V => (l V).2) odd
      (fun i r => rise i (.inr r))
  | raise y i j k l₀ m₀ x r s a h _ =>
    exact (g _ _ .stem).window_update lim q (Nat.succ_ne_zero _)
      (.raise y i j k l₀ m₀ x r s a h) v l odd
  | adjust _ o w i =>
    refine Recorded.replace (i ?_ (lim.take Set.Subset.rfl (fun _ _ v => v) (fun i t => (w i t).1.symm)) v l o ?_) o (fun i b => (w i b).2)
    · intro γ b h
      exact (g _ _ h).change (fun i y => ⟨(w i (h.sub y)).1,(w i (h.sub y)).2.2⟩)
    · exact fun j t => (w j t).1.le.trans (rise _ t)

end NR53.Repair.Actual.Forest

