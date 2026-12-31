import NR53.InitLabPeriodTransferSlots
import NR53.InitLabPeriodUnchangedRows
import NR53.FoldRead
import NR53.InitLabPeriodCodeReal
import NR53.InitLabPeriodSelected
import NR53.InitLabPeriodLaunchpad
import NR53.InitLabPeriodReentry

/-! The pivot read from the reindexed file is exactly the side witness selected in the old session. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open UpperFile UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
open Spin.Fold
variable {root' : Fin x.width → Fin x.width} {k : ℕ} {v : Slip F (Fin x.width)}
namespace Bound

theorem tally_pivot {n₀ : ℕ} (s₀ : Fin n₀ → Bool) (i : Fin n₀)
    (R T : List (Fin n₀)) (l : i ∈ T ↔ i ∈ R) :
    signs (switched s₀ T) i = onSide {i | i ∈ R} (signs s₀) i := by
  by_cases v : i ∈ T
  · have m := l.mp v
    cases p₁ : s₀ i <;> simp [signs,switched,onSide,v,m,p₁]
  have m := mt l.mpr v
  cases p₁ : s₀ i <;> simp [signs,switched,onSide,v,m,p₁]

theorem moved_pivot {s' : Fin x.width → Bool} {i : Fin x.width} {j : Fin α.1.1}
    (u : Repacked x α c root π q s' A₁ C e φ a Q G f T)
    (h : Has (orderTag x.width x.job.1) k v)
    (p₁ : Point (x.job.archive (Equiv.refl _)) (x.job.session (Equiv.refl _))
      {i | i ∈ Z} (signs s) k v.center i)
    (sub : v.domain ⊆ c.zone)
    (inside : Selected (x.cooledAt α) α.1.1 k j)
    (pin : (x.cooledAt α).pin α.1.1 (k+1) j = j) :
    e j = i := by
  have sl : Slots e (x.job.next (Equiv.refl (Fin x.width)))
      (Refill.tag (x.cooledAt α) α.1.1) := u.layout.slots
  have here := (h.area i).mp ((p₁.area i).mpr (p₁.inside i p₁.live))
  obtain ⟨a,rfl⟩ := u.zone (sub here)
  have f₁ : ((x.cooledAt α).flags k).1 = a.val :=
    sl.pin _ h.valid a ((next_key (x₀:=x.job) h.valid).trans p₁.selected)
  exact congrArg e (Fin.ext ((new_key inside pin (f₁.trans_lt a.isLt)).symm.trans f₁))

theorem row_flow {π' : Fin x.width → ℤ} {j : Fin α.1.1} {L : Set (Fin α.1.1)}
    (u : Repacked x α c root' π' q (switched s (Z++W)) A₁ C e φ a Q G f T)
    (z : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (d : Eligible x M D Z)
    (h : Has (orderTag x.width x.job.1) k v)
    (inside : j ∈ L)
    (pin : (x.cooledAt α).pin α.1.1 (k+1) j = j)
    (area : ∀ i, Selected (x.cooledAt α) α.1.1 k i ↔ i ∈ L) :
    Rebalance e (Skew.Hubs.side (small α.1.1 (x.cooledAt α).rows)) L j s v.domain v.center := by
  have sub := old_zone z h
  have along (i : Fin α.1.1) : i ∈ L ↔ e i ∈ v.domain := (area i).symm.trans (incident u h i)
  have bij : Set.BijOn e L v.domain := by
    refine ⟨fun i m => (along i).mp m,e.injective.injOn,?_⟩
    intro i m
    obtain ⟨b,rfl⟩ := u.zone (sub m)
    exact ⟨b,(along _).mpr m,rfl⟩
  obtain ⟨a₁,P⟩ := marked_point z d h
  have y := moved_pivot u h P sub ((area _).mpr inside) pin
  obtain ⟨V₁,e₀,r₁,s₁⟩ := P.side
  let Z₁ : List (Fin x.width) := V₁
  have mask (i) : i ∈ Z₁ ↔ i ∈ v.domain ∧ i ∈ Z :=
    (r₁ i).trans (and_congr_left' ((P.area i).symm.trans (h.area _)))
  refine tally_of_local bij inside Z₁ e₀ (fun _ m => ((mask _).mp m).1) ?_ ?_
  · intro i m
    have t₀ := (along _).mp m
    have l₁ : e i ∉ W := fun l₀ => z.outside _ l₀ (sub t₀)
    have eq : e i ∈ Z++W ↔ e i ∈ Z₁ := List.mem_append.trans
      ((or_iff_left l₁).trans ((mask _).trans (and_iff_right t₀)).symm)
    rw [row_sign u]
    change (if e i ∈ Z++W then !s (e i) else s (e i)) = (if e i ∈ Z₁ then !s (e i) else s (e i))
    exact ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)
  erw [← s₁,y]
  have h₀ : a₁ ∈ v.domain := y ▸ (along _).mp inside
  have l₀ : a₁ ∈ Z₁ ↔ a₁ ∈ Z := (mask _).trans (and_iff_right h₀)
  exact tally_pivot s a₁ Z Z₁ l₀

end Bound
end

/-! The chronological projection keeps each incidence and length and transports the weighted row count on individual postings. -/
section
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Wedge.Spin.Fold
variable {e : Fin n ↪ Fin m} {γ₀ : Fin m → Bool} {L₀ : Set (Fin m)}
  {j₀ : Fin m} {lit : Mem Bool} {κ : Replace.Packet F}
  {xs : List (Slip F (Fin m))} {b₀ : Slip F (Fin m)}
namespace Bound

section

structure Transfer (x : Refill.File F) (e : Fin n ↪ Fin m)
    (κ : Replace.Packet F) (γ₀ : Fin m → Bool) : Prop where
  count : x.count = κ.1
  selected : ∀ k v, Has (orderTag m κ) k v →
    ∀ i, Selected x n k i ↔ e i ∈ v.domain
  length : ∀ k v, Has (orderTag m κ) k v →
    (x.flags k).2.2.2.1 = v.width
  sum : ∀ k v, Has (orderTag m κ) k v →
    ∀ j K, j ∈ K → x.pin n (k+1) j = j → (∀ i, Selected x n k i ↔ i ∈ K) →
    Rebalance e (Hubs.side (small n x.rows)) K j γ₀ v.domain v.center

namespace Transfer
variable (g : Transfer x e κ γ₀)
include g

theorem added (r : Has (orderTag m κ) o b₀) (i : Fin n) (v : k ≤ o) :
    driven x i k (o+1) = debit (e i) b₀ + driven x i k o := by
  by_cases u : Selected x n o i
  · rw [driven_write v u,g.length o b₀ r,debit,ite_eq_left ((g.selected _ _ r i).mp u)]
  rw [driven_skip u,debit,ite_eq_right (mt (g.selected _ _ r i).mpr u),Nat.zero_add]

theorem total (r : Fold.Read (orderTag m κ) 0 xs) (i : Fin n) :
    driven x i 0 xs.length = expense (e i) xs := by
  induction xs with
  | nil => exact driven_self x i 0
  | cons b xs ih =>
    rw [Fold.Read,zero_add] at r
    rw [List.length_cons,g.added r.1 _ (Nat.zero_le _),ih r.2,expense]

theorem positive (r : Fold.Read (orderTag m κ) 0 xs)
    (q : Policy lit γ₀ H (e j) d xs) (u : Selected x n k j)
    (v : k < xs.length) : 0 < driven x j k xs.length := by
  induction xs generalizing d with
  | nil => exact False.elim (Nat.not_lt_zero _ v)
  | cons b xs ih =>
    rw [Fold.Read,zero_add] at r
    rw [List.length_cons] at v ⊢
    rw [Policy] at q
    rw [g.added r.1 j (Nat.le_of_lt_succ v)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with a|rfl
    · exact (ih r.2 q.2 a).trans_le (Nat.le_add_left _ _)
    have z₁ := (g.selected _ _ r.1 j).mp u
    rw [debit,ite_eq_left z₁]
    have := (q.1 z₁).2.1
    omega

theorem traced (r : Fold.Read (orderTag m κ) 0 xs)
    (q : Policy lit γ₀ H (e j) d xs)
    (m₀ : j ∈ K) (y : x.pin n (k+1) j = j) (u : ∀ i, Selected x n k i ↔ i ∈ K)
    (v : k < xs.length) (w : d < driven x j k xs.length) :
    Bequest (Hubs.side (small n x.rows)) H j K := by
  induction xs generalizing d with
  | nil => exact False.elim (Nat.not_lt_zero _ v)
  | cons b xs ih =>
    rw [Fold.Read,zero_add] at r
    rw [List.length_cons] at v w
    rw [Policy] at q
    rw [g.added r.1 j (Nat.le_of_lt_succ v)] at w
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with a|rfl
    · have := g.positive r.2 q.2 ((u j).mpr m₀) a
      exact ih r.2 q.2 a (by omega)
    have z₁ := (g.selected _ _ r.1 j).mp ((u j).mpr m₀)
    rw [debit,ite_eq_left z₁,driven_self,Nat.add_zero] at w
    exact shifts (g.sum _ _ r.1 j K m₀ y u) ((q.1 z₁).2.2.2 w)

end Transfer

end

/-! The postorder transfer reestablishes both clock inequalities at virtual leaves and row allowances on every real branch below the current threshold. -/
def Substantial (n D t H : ℕ) (x : Refill.File F) (mask : Mem Bool) :=
  ∀ k < x.count, ∀ (j : Fin n) (K : Set (Fin n)), j ∈ K → x.pin n (k+1) j = j →
    (∀ i, Selected x n k i ↔ i ∈ K) → (∀ i ∈ K, mask i.val ≠ true) →
    4*D+t < through (x.pile n x.count j) (x.pile n (k+1) j).2.1 →
    Bequest (Hubs.side (small n x.rows)) H j K

theorem Substantial.spare (g : Substantial n D t H x mask) : Spare n D t H x mask := by
  intro k y j L h r area real w time
  exact (g k y j L h r area real time).trim h w

theorem Carried.project {src : Mem ℕ}
    (v : Carried lit γ₀ H D t src κ) (g : Transfer x e κ γ₀)
    (showing : ∀ i : Fin n, mask i.val = true → lit (e i).val = true)
    (copy : ∀ i : Fin n, mask i.val = true → len i.val = src (e i).val) :
    Distance n D t x mask len ∧ Substantial n D t H x mask := by
  obtain ⟨xs,⟨w,r⟩,f,y⟩ := v
  have l := g.count.trans w
  have a (i : Fin n) :
      pathLength (x.pile n x.count i) (x.pile n x.count i).2.1 = expense (e i) xs := by
    rw [← driven_start,l,g.total r]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i h
    rw [a]
    exact (y _ (showing _ h)).1
  · intro i h
    rw [a,copy _ h]
    exact (y _ (showing _ h)).2
  intro k time j L pin fixed area real z₁
  refine g.traced r (f (e j)) pin fixed area (time.trans_eq l) ?_
  rw [← l,driven_end time ((area _).mpr pin)]
  exact z₁

/-! A physical single-branch certificate localizes the list inequalities on that branch and all its children. -/
theorem Codes.covered (w : Codes x mask u j L) (g : Substantial n D t H x mask)
    (size : x.width = n) (real : ∀ i ∈ L, mask i.val ≠ true)
    (dep : ∀ i ∈ L, TrueDepth (x.pile n x.count i))
    (eq : ∀ i ∈ L, (u i).2.1 ≤ marksAt n D t mask x i.val) :
    Covered (Hubs.side (small n x.rows)) H u L j := by
  induction w with
  | pair _ _ a => exact .small (.inl a)
  | virtual _ a y _ =>
    exact (y ⟨j,j,fun i h => (real _ h (a _ h)).elim⟩).elim
  | @post u j L k p time head pin area active level amount _ ih =>
    refine .node active (g _ time j L head pin area real ?_) ?_
    · have v := selected_after size (dep _ head) (real _ head)
        ((active _ head).trans_le (eq _ head))
      refine v.trans_le (path_mono _ (Nat.add_le_add_right (Nat.sub_le_sub_left ?_ _) _))
      rw [← level _ head]
      exact eq _ head
    intro b r
    refine ih _ r (fun i h => real _ h.1) (fun i h => dep _ h.1) ?_
    intro i h
    exact (Nat.sub_le _ _).trans (eq _ h.1)

theorem record_codes (r : Record x root E k L)
    (current : ∀ i : Fin n, x.root i.val = (root i).val)
    (pin : j ∈ L) (eq : x.pin n (k+1) j = j)
    (real : ∀ i ∈ L, mask i.val ≠ true) :
    Codes x mask (x.pile n (k+1)) j L := by
  obtain ⟨o,a,α,l,π,p,s,P,B,e,rfl,rfl,lab,even,base,paint,clean,fit⟩ := r
  have u := coded_real e current lab even base paint clean fit real j pin
  rw [Spin.Structure.nodes,← Nat.add_assoc,eq,
    show {i | (Spin.Structure.stretchBy l α).together i j} = α.zone from
      Set.ext fun _ => and_iff_left pin] at u
  exact u

theorem enough_pair (h : TwoAxes L) :
    Enough c γ H z j L := by
  intro _
  exact ⟨fun i => ((z i).1,c.mark i.val,(z i).2.2),fun _ _ =>
    ⟨rfl,fun _ _ => rfl⟩,.small (.inl h)⟩

/-! At the first long branch the surviving frame prefix is exactly the one recorded in the untouched part of the next stock. -/
theorem Launchpad.cover_match (w : Launchpad x τ b real root mask v X)
    (q : Face x root X E p P B) (sp : Substantial n D t H x mask)
    (dep : ∀ i ∈ X.zone, TrueDepth (x.pile n x.count i))
    (d : ℕ) (len : Mem ℕ) :
    Matching x mask (marksAt n D t mask x) X.zone
      (Enough (deck n m d D t x (raw n x real) b v mask) (Hubs.side (small n x.rows))
        H (shows x n mask len)) := by
  refine ⟨fun _ _ _ two _ => enough_pair two,?_,?_⟩
  · intro j K _ wide hidden _ real
    exact (wide ⟨j,j,fun i h => (real _ h (hidden _ h)).elim⟩).elim
  intro k time j K sub pin eq area shown level pos _
  have e : Disjoint K X.hidden := Set.disjoint_left.mpr
    (fun i u g => shown i u ((w.marks i).mpr g))
  have r := record_upper q.tape w.labels q.leaves (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro i l;omega) q.fits (Nat.zero_le _) (by rwa [zero_add,← w.count]) area e
  have u₁ := record_codes r w.current pin eq shown
  refine ⟨_,?_,u₁.covered sp w.size shown (fun _ h => dep _ (sub h))
    (fun _ h => (level _ h).symm.le)⟩
  intro i h
  refine ⟨(level _ h).symm,?_⟩
  intro l g
  rw [shows,adjusted,anchor,ite_eq_right (shown _ h)]
  exact (Fast.read_kept (x:=x) (i:=i.val) time
    (show l < (x.pile n (k+1) i).2.1 from g.trans_eq (level _ h))).symm

/-! The next launch again has the lower subtree bounds, including when the dormant labels have to be extended. -/
section

theorem Launchpad.resilient (w : Launchpad x τ b real root mask v X)
    (q : Face x root X E p P B)
    (a₀ : Surround y x X f p)
    (t₀ : Tops x E root (origins x n) p x.count X.full B P f G)
    (s : Distance n D t x mask len)
    (sp : Substantial n D t H x mask) (d : ℕ) :
    Resilient n (deck n m d D t x (raw n x real) b v mask) H
      (deposited n x mask len y) := by
  unfold Resilient
  rw [a₀.side,show piles n (deposited n x mask len y) = shows x n mask len from
    deposited_piles w.size]
  exact w.shelter q a₀ t₀ s (w.cover_match q sp (fun i _ => w.regular q t₀ i) d len)
    (fun _ _ small _ => enough_pair small)

namespace Dormant

variable (a₀ : Dormant τ root X) (q : Face x root X E p P B)
    (count : x.count = X.nodes)
    (key : ∀ i : Fin n, x.root i.val = (root i).val)
    (mem : ∀ i, real i.val = (Recording.label τ i).val)
include a₀

include q count key mem

theorem substantial (sp : Substantial n D t H x mask) : Substantial n D t H (refreshed n x real) mask := by
  intro k time j K h pin area vis high
  have r : k < x.count := time
  have y := q.tape.kept.taped.span.inside k (Nat.zero_le _)
    (by rw [zero_add,← count];exact r) j ((area j).mpr h)
  change 4*D+t < through ((refreshed n x real).pile n x.count j)
    ((refreshed n x real).pile n (k+1) j).2.1 at high
  rw [a₀.pile q count key mem j x.count le_rfl,a₀.pile q count key mem j _ r] at high
  refine sp k r j K h ?_ area vis high
  simpa only [File.pin,a₀.seen key mem y] using pin

end Dormant
namespace InPort

variable (w : InPort x τ b root mask v X) (q : Face x root X E p P B)
    (g : Tops x E root (origins x n) p x.count X.full B P f G)
include w q

include g

set_option maxHeartbeats 1000000 in
theorem covered (u₀ : Mem F) (d : ℕ)
    (s : Distance n D t x mask len) (sp : Substantial n D t H x mask) :
    let z₀ := incoming x v b u₀ m d D t mask len
    Resilient n z₀.stock H z₀.restored := by
  have a := w.dormant q
  have j := w.launch q
  have e := j.resilient (a.face q b.2.1) (w.dock q u₀ g)
    (a.tops q w.count w.current w.entries g)
    (a.distance q w.count w.current w.entries s)
    (a.substantial q w.count w.current w.entries sp) d
  intro z₀
  unfold Reentry.restored Reentry.depot Reentry.stock Reentry.mapped Reentry.file
  rw [show z₀.width = n from w.size]
  exact e

end InPort

end

end Bound
end

/-! The actual upper reversal preserves the virtual lengths and the local row bounds for the next invocation of the stock algorithm. -/
section
open UpperFile UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
open Spin.Fold
variable {root' : Fin x.width → Fin x.width} {k : ℕ} {v : Slip F (Fin x.width)}
namespace Bound

theorem project_back {π' : Fin x.width → ℤ} {H₀ D₀ t₀ : ℕ} {len : Mem ℕ} {lit : Mem Bool}
    (u : Repacked x α c root' π' q (switched s (Z++W)) A₁ C e φ a Q G f T)
    (z : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (d : Eligible x M D Z)
    (v : Carried lit s H₀ D₀ t₀ len x.job.1)
    (flags : ∀ i : Fin x.width, x.cut i.val = true → lit i.val = true) :
    Distance α.1.1 D₀ t₀ (x.cooledAt α) (x.virtualAt α)
      (tab 0 α.1.1 (fun i => len (α.2.1 i))) ∧
    Substantial α.1.1 D₀ t₀ H₀ (x.cooledAt α) (x.virtualAt α) := by
  have sl : Slots e (x.job.next (Equiv.refl (Fin x.width)))
      (Refill.tag (x.cooledAt α) α.1.1) := u.layout.slots
  have g : Transfer (x.cooledAt α) e x.job.1 s :=
    ⟨sl.length,fun _ _ h => incident u h,fun _ _ h => duration u h,
      fun _ _ h _ _ => row_flow u z d h⟩
  refine v.project g (fun i t₁ => flags (e i) ?_) ?_
  · exact (z.virtual _).mpr (u.print.frame.hidden.mp ((u.mask _).mp t₁))
  intro i _
  rw [tab_in _ _ i.isLt,show α.2.1 i.val = (e i).val from u.layout.label i]

end Bound
end

end NR53.Branched.Rescan.Period
