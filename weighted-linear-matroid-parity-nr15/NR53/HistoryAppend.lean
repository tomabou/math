import NR53.HistoryFrame
import NR53.HistoryLower

/-! A stationary step with no new axis keeps both pointers. A nontrivial extension uses the same pivot and an upper accounting vertex. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {k j : H} {i : Fin n}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : H → Slot} {Y : H → Finset (Sample (Fin n))}
variable [Fintype H]
open Recovery.Pins
variable [Fintype U] {G : R.Resolution} {C : Mem Card} {g : Grid F} {w : Mem F} {l : Mem Pointer}
  {z : Fin n → F} {A : Form F (Fin n → F)} {idx off : ℕ}
namespace RowStep
variable (t : RowStep G k pin γ Q π ρ τ C g w A z)
  (f : Formed q R {j | G.together k j} γ pin Q π τ Y a B W)
variable {f} (r : f.Same j) (u : R.hub j = pin)

section

include t r

include u in
theorem more :
    Extends pin (Q j) (mount G k pin z A Q) π ρ {i | R.ofAxis i = j} 
      {i | G.together k (R.ofAxis i)} := by
  have sub : {i | R.ofAxis i = j} ⊆ {i | G.together k (R.ofAxis i)} := by
    intro i v
    change G.together _ _
    rw [show R.ofAxis i = j from v]
    exact r.child
  apply Extends.single (k:=j) r.child sub t.piv
  · intro i b
    apply t.clean
    rw [← u,R.own]
    exact b
  obtain ⟨d,e⟩ := t.add
  exact ⟨d,fun i v => e i (sub v)⟩

theorem upper (b : modeKey M R γ {j | G.together k j} pin a s) :
    Layer G k pin π τ Q (q.node f.idx true) (Grove.returnLink j f.idx) s C g w := by
  rw [← r.main b]
  exact t.pack (q.toEnds.grove.across q.main.picks _ _ _) r.match_upper

include u in
theorem still (e : {i | G.together k (R.ofAxis i)} = {i | R.ofAxis i = j}) :
    Entry q (rangeOf R {j | G.together k j} γ pin)
      (spanLog R {j | G.together k j} γ pin Y)
      (mount G k pin z A Q) pin ρ τ (a j) B W := by
  have h := r.record
  rw [point_set,u] at h
  have l := t.more r u
  rw [e] at l
  have y := t.star j r.child
  rw [u] at y
  have b : rangeOf R {j | G.together k j} γ pin ∈ spanLog R {j | G.together k j} γ pin Y :=
    mem_insert_self _ _
  refine ⟨f.past,f.cell,fun v => (notMem_empty _ (v ▸ b)).elim,fun _ => ?_,
    iff_of_true ((f.valid j r.child).bit.mpr r.live) b⟩
  rw [range_set]
  change Stored q f.idx _ _ _ _ {i | G.together k (R.ofAxis i)} _ _ _
  rw [e]
  exact h.advance l y

end

/-! All marked rows stay in the bottom of the class. Every other child is an original pair with direct access. -/
section

include t r

theorem pale (i : Fin n) (v : G.together k (R.ofAxis i)) (n : R.ofAxis i ≠ j) : τ i = -1 := by
  have x : γ i ≠ true := fun e => n (r.marked v ((f.mark i).mp e))
  rw [t.side,sign,ite_eq_right x]

theorem rows (i : Fin n) (v : R.ofAxis i = j) (b : τ i = 1) : i ∈ q.A f.idx := by
  have e : γ i = true := by 
    rw [t.side,sign] at b
    split at b
    · assumption
    norm_num at b
  have u : i ∈ (rangeOf R {j | G.together k j} γ pin).1 :=
    range_mem.mpr (by rw [v]; exact r.child)
  have w : i ∈ q.B f.idx := (q.toEnds.finish _ (f.cell.sub (mem_insert_self _ _))).1 u
  have h : i ∈ q.A f.idx ∩ M := by rw [q.toEnds.fix];exact mem_inter.mpr ⟨w,(f.mark i).mp e⟩
  exact (mem_inter.mp h).1

omit t in
theorem simple (links : ∀ i, G.together k i → i ≠ j → l (R.hub i).val = (a i).head)
    (i : H) (v : G.together k i) (n : i ≠ j) :
    Book.available (Q i) (R.hub i) {x | R.ofAxis x = i} π τ (l (R.hub i).val)
      ((Grove.returnLink j f.idx i).map (q.node f.idx true).atNode) (q.node f.idx true).m B W := by
  have p := (f.valid i v).plain (r.ordinary v n)
  rw [point_set] at p
  have e : (q.node f.idx true).m = massOf M := q.mass _
  have y : Grove.returnLink j f.idx i = none := ite_eq_right n
  rw [y,e,links i v n]
  exact p

end

/-! Verify every requested child of a new layer, including the first one where the test can still have entries in the base. -/
section

include t r
variable (head : l pin.val = (a j).root)
  (links : ∀ i, G.together k i → i ≠ j → l (R.hub i).val = (a i).head)
  (m : modeKey M R γ {j | G.together k j} pin a s)
include u head links

include m
set_option maxHeartbeats 750000 in
theorem validate (eq : Set.EqOn B D₀ W) (v : Mem F)
    (test : ∀ i ∈ (if (a j).depth = 0 then (∅ : Set (Fin n)) else {i | R.ofAxis i = j}),
      Substitute.Pool.atN n v i = 0) :
    Requests G k π τ Q (q.node f.idx true) (Grove.returnLink j f.idx) l v D₀ := by
  have g := r.record
  rw [point_set,u] at g
  have m₀ : (q.node f.idx true).m = massOf M := q.mass _
  have y : Grove.returnLink j f.idx j = some (some (f.idx,false)) := ite_eq_left rfl
  by_cases e : (a j).depth = 0
  · have h : Saved G k π τ Q (q.node f.idx true) (Grove.returnLink j f.idx) l B W := by
      intro i w
      by_cases d : i = j
      · subst i
        rw [m₀,y,u,head]
        exact (g.first e).2
      exact simple r links _ w d
    exact h.requests eq
  rw [ite_eq_right e] at test
  obtain ⟨U,d,x,h,b⟩ := g.base
  apply (t.upper r m).shallow (j₀:=j) u (t.pale r) test y _ x h (t.rows r)
  · exact fun i w d => simple r links i w d _ eq
  rw [head,m₀]
  exact b _ eq

end

/-! Certify the updated pair of pointers and the new table at a genuine extension. Only the data at the two new addresses are required. -/
section

include t r
variable (head : l pin.val = (a j).root)
  (links : ∀ i, G.together k i → i ≠ j → l (R.hub i).val = (a i).head)
  (m : modeKey M R γ {j | G.together k j} pin a s)
include u head links

include m
set_option maxHeartbeats 700000 in
theorem append {y : Mem Selector} (nam : p ≤ n)
    (neq : {i | G.together k (R.ofAxis i)} ≠ {i | R.ofAxis i = j})
    (data : B idx = storeSeed (seed n s pin.val C g w l)) (bright : idx ∉ W)
    (new : Stored.Update (a j) idx {i | R.ofAxis i = j} {i | G.together k (R.ofAxis i)} y)
    (saved : B off = junction F n y) :
    Entry q (rangeOf R {j | G.together k j} γ pin)
      (spanLog R {j | G.together k j} γ pin Y)
      (mount G k pin z A Q) pin ρ τ ((a j).extend off y) B (insert off (insert idx W)) := by
  have h := (t.upper r m).outlet (A:=A) (z:=z) (q.names nam) data bright
    (fun _ e => t.validate r u head links m e) t.add
  have g := r.record
  rw [point_set,u] at g
  have b : rangeOf R {j | G.together k j} γ pin ∈ spanLog R {j | G.together k j} γ pin Y :=
    mem_insert_self _ _
  refine ⟨f.past,f.cell,fun v => (notMem_empty _ (v ▸ b)).elim,fun _ => ?_,iff_of_true rfl b⟩
  rw [range_set]
  have l : W ⊆ insert off (insert idx W) := 
    (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  exact (g.keep (D₀:=B) (fun _ _ => rfl) l).attach (t.more r u) t.next neq new
    (Set.mem_insert _ _) saved (h.keep (fun _ _ => rfl) (Set.subset_insert _ _))

end

end RowStep

end NR53.Packing
