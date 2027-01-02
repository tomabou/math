import NR53.WideLabMasksPay
import NR53.PostReturn
import NR53.FileRows
import NR53.RestitchSync
import NR53.LeadProject
import NR53.WideLabRedoRequest

/-! The session's pivots and vectors constitute one ordinary postorder packet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open Branched Branched.Restitch Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
  {s : Script} {x y : Grid F}
  {α : Spin.Structure (Fin n)} {π τ χ : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L : Set (Fin n)} {l : ℤ} {i a : Fin n} {v : Fin n → F} {r₀ : Bool}
  {e : Fin m ↪ Fin n} {h₀ : Refill.File F}
local notation "pt" => Postorder.Split.cut

section
open Replace.Adaptive

def refreshed (s : Script) (n : ℕ) (x : Grid F) : Replace.Packet F :=
  (s.count,(n,tab (0,(fun _ => 0),0,0,fun _ => false) s.count (fun k =>
    ((s.session n x).address k,(fun _ => 0),s.target k,s.duration k,masks s.1 k))),
   rectangle s.count n (fun k i => 
     Replace.unit F ((s.session n x).address k) i - ((s.session n x).result.1.1 k).2 i))

def tape (s : Script) (n : ℕ) (x : Grid F) : Archive F (Fin n) :=
  Branched.orderTag n (s.refreshed n x)

theorem flags (d : o < s.count) :
    (s.tape n x).flags o =
      ((s.session n x).address o,(fun _ => 0),s.target o,s.duration o,masks s.1 o) := by
  change (s.refreshed n x).2.1.2 o = _
  simp only [refreshed,tab_in _ _ d]

theorem written (w : WrittenAt (s.session n x) o L π τ χ l a v B) :
    (s.tape n x).Known o L π τ χ l a v B := by
  have d : o < s.count := w.valid
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · intro i
    rw [Archive.zone,flags d]
    exact w.zone i
  · rw [flags d];exact w.time
  · rw [flags d];exact w.goal
  · rw [flags d];exact w.chose
  rw [← w.record]
  funext i
  change rectangle s.count n (s.refreshed n x).2.2 o i.val =
    axis F i a - ((s.session n x).result.1.1 o).2 i.val
  have b : (s.session n x).address o = a.val := w.chose
  simp only [rectangle_in _ d i.isLt,refreshed,b]
  exact congrArg (· - ((s.session n x).result.1.1 o).2 i.val)
    (Replace.unit_at F (Equiv.refl _) a i)

theorem again (w : Kept (WrittenAt (s.session n x)) r₀ o α π τ χ P₀ B) :
    Kept (s.tape n x).Known r₀ o α π τ χ P₀ B := by
  induction w with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d a b => exact .merge a b d
  | raise _ a b c d f g h i j k u => exact .raise u a b c d f g h i j (written k)
  | adjust _ a b c => exact .adjust c a b

end

/-! Each old slot is read from the actual session even after projecting axes. -/
section

theorem pass (w : Crop.Slots e (s.tape n x) (Refill.tag h₀ m)) (u : L ⊆ Set.range e)
    (t : Appears (s.session n x) k L) :
    ∃ a, Pass h₀ (s.session n x) e L k a := by
  obtain ⟨X,y,π,p,s',l,j,v,B,b,r⟩ := t
  obtain ⟨a,rfl⟩ := u (y b)
  have q := written r
  have h : k < h₀.count := q.valid.trans_eq w.length.symm
  have z (i) : Selected h₀ m k i ↔ e i ∈ X := (w.zone _ q.valid _).trans (q.area (e i))
  refine ⟨a,r.valid,fun i d => y ((r.zone i).mp d),(z a).mpr b,fun i =>
    (z i).trans (r.zone _).symm,(w.time _ q.valid).trans (q.time.trans r.time.symm),r.chose,
    w.pin _ q.valid a q.pin,?_⟩
  intro i d p₀ g₀
  have y₀ := (z i).mp d
  rw [r.prices _ y₀,r.prices _ b] at p₀
  apply r.fav _ p₀
  have a₀ : h₀.vectors k i.val = v (e i) :=
    (rectangle_in h₀.vectors h i.isLt).symm.trans ((w.row k q.valid i).trans (congrFun q.row _))
  rwa [← a₀]

structure Inked (s : Script) (x : Grid F) (h₀ : Refill.File F)
    (e : Fin m ↪ Fin n) (L : Set (Fin n)) : Prop where
  length : h₀.count = s.count
  room : L ⊆ Set.range e
  step : ∀ k < h₀.count, ∃ a, Pass h₀ (s.session n x) e L k a

theorem inked (w : Crop.Slots e (s.tape n x) (Refill.tag h₀ m)) (u : α.zone ⊆ Set.range e)
    (r : Kept (WrittenAt (s.session n x)) r₀ 0 α π τ χ P₀ B)
    (y : s.count = α.nodes) : Inked s x h₀ e α.zone := by
  have b : h₀.count = s.count := w.length
  refine ⟨b,u,fun k h => pass w u (occurs r.taped (Nat.zero_le _) ?_)⟩
  rwa [zero_add,← y,← b]

namespace Inked
variable (v₀ : Inked s x h₀ e L)
include v₀

theorem extent_at (b : k ≤ h₀.count) (i : Fin m) :
    (Heavy.prefixAt n (masks s.1) k).1 (e i).val = Restitch.extent h₀ m i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b₀⟩ := v₀.step k b
    have eq (i : Fin m) : masks s.1 k (e i).val = true ↔ Selected h₀ m k i :=
      (b₀.area i).symm
    have c : Heavy.size n (masks s.1 k) = {i | Selected h₀ m k i}.ncard :=
      Heavy.count (e:=e) e.injective eq (fun j h => v₀.room (b₀.inner j h))
    rw [Heavy.prefixAt,Heavy.size_next (e i).isLt,c,ih (Nat.le_of_succ_le b),
      Restitch.extent,if_congr (eq i) rfl rfl]

end Inked

end

/-! The batched session gives priority to the appropriate child in the restored file. -/
theorem Inked.priority (r : Inked s x h₀ e L) (sz : s.1.span = n)
    (p : ∀ i, e i ∈ L → h₀.table.2 i.val = s.prices (e i).val) :
    Priority h₀ m := by
  have u (k) (h : k ≤ h₀.count) : Restitch.Synced h₀ (s.session n x) e L k := by
    induction k with
    | zero =>
      intro i a
      exact ⟨p i a,iff_of_false id Bool.false_ne_true⟩
    | succ k ih =>
      obtain ⟨a,b⟩ := r.step k h
      exact b.advance r.room (ih (Nat.le_of_succ_le h))
  intro k h j a i mem fav d v ext
  obtain ⟨a₀,b⟩ := r.step k h
  have eq : j = a₀ := Fin.ext (a.symm.trans b.pin)
  subst j
  have z₀ := u k h.le
  have r₀ := z₀ i (b.inner _ ((b.area i).mp mem))
  have q₀ := z₀ a₀ (b.inner _ ((b.area a₀).mp b.held))
  have y₀ := b.step i mem (r₀.1.symm.trans (d.trans q₀.1)) v
  let head := fun i => (Replace.Adaptive.guides (s.input n x) k).2 (e i).val
  change Heavy.score n (s.1.allBids k (e i).val) (head i) ≤
    Heavy.score n (s.1.allBids k (e a₀).val) (head a₀) at y₀
  have a₁ : s.1.allBids k = Heavy.bids n (Heavy.prefixAt n (masks s.1) k) := by
    rw [Sheet.allBids,sz,Heavy.stored (h.trans_eq r.length)]
  rw [a₁] at y₀
  have key := Heavy.compare (Heavy.order n (masks s.1) k)
    (e i).isLt (e a₀).isLt y₀
  rw [r.extent_at h.le,r.extent_at h.le] at key
  exact q₀.2.mpr ((key.2 (le_antisymm key.1 ext)).1 (r₀.2.mp fav))

/-! Each adjacent pair in one segment has identical pivot, by priority and the constant grade test. -/
section
variable {grades : ℕ → ℤ}

structure Regular (s : Script) (χ : Fin n → ℤ) (grades : ℕ → ℤ) : Prop where
  many : ∀ k < s.cuts.1, ∀ o, pt s.cuts k ≤ o → o < tip s.cuts k →
    Replace.Adaptive.many n (s.action o) = true
  stable : ∀ k < s.cuts.1, ∀ o, pt s.cuts k ≤ o → o < tip s.cuts k →
    grades o = grades (o+1)
  rows : ∀ k < s.cuts.1, ∀ o, pt s.cuts k ≤ o → o < tip s.cuts k →
    ∀ i : Fin n, masks s.1 (o+1) i.val = true → χ i = 1 → masks s.1 o i.val = true

theorem Inked.traced (r : Inked s x h₀ e L)
    (p : ∀ i, e i ∈ L → tones m h₀.rows i = χ (e i))
    (w : ∀ k < h₀.count, FollowsAt h₀ m k) :
    Traced (s.session n x) χ [] h₀ e L := by
  refine ⟨r.room,r.length,fun i a => ?_,fun k h => r.step k (h.trans_eq r.length.symm),w⟩
  simp [sideAt,onSide,p i a]

theorem mono (v : Correct s.1) (a : s.width = n) (h : k < s.cuts.1)
    (c : pt s.cuts k ≤ o) (b : o < tip s.cuts k) :
    ∀ i, (s.session n x).group o i → (s.session n x).group (o+1) i := by
  have h₀ : tip s.cuts k + 1 = pt s.cuts (k+1) := v.blocks.next h
  have y := v.chain h
  intro i
  have u : i.val < s.width := i.isLt.trans_eq a.symm
  have x₀ := y.face o c (by change o < pt s.cuts (k+1);omega) i.val u
  have x₁ := y.face (o+1) (c.trans (Nat.le_succ _))
    (by change o+1 < pt s.cuts (k+1);omega) i.val u
  intro t
  exact x₁.mpr ((x₀.mp t).trans (Nat.le_succ _))

theorem turn (v : Correct s.1) (a : s.width = n)
    (r : Traced (s.session n x) χ [] h₀ e L)
    (p : Regular s χ grades) (h : k < s.cuts.1) (c : pt s.cuts k ≤ o) (b : o < tip s.cuts k)
    {i j : Fin n} (i₀ : χ i = grades o) (i₁ : χ j = grades (o+1))
    (f : Signal (s.session n x) o i) (g : Signal (s.session n x) (o+1) j) :
    i = j := by
  have eq : sideAt [] χ = χ := by funext i;simp [sideAt,onSide]
  have w := r.edge g.valid (p.many _ h _ c b) (mono v a h c b) (by
    rw [eq];exact p.rows _ h _ c b) f.selected g.selected
  rw [eq] at w
  rcases w with d|⟨d,t⟩
  · exact d
  have := p.stable _ h _ c b
  omega

/-! Every segment admits the pivot needed for a valid compressed execution. -/
theorem steady (v : Correct s.1) (a : s.width = n)
    (r : Traced (s.session n x) χ [] h₀ e L)
    (p : Regular s χ grades)
    (b : Marks (s.session n x) grades 0 s.count L χ) : s.Chains n x := by
  intro k h
  have eq : pt s.cuts k + len s.cuts k = tip s.cuts k := Agenda.position v.blocks h
  have u : tip s.cuts k < s.count := v.blocks.room h
  obtain ⟨i,_,f,g⟩ := b (pt s.cuts k) (Nat.zero_le _) (by omega)
  refine ⟨i,fun j y => ?_,fun j y => mono v a h (Nat.le_add_right _ _)
    (by rw [← eq];exact Nat.add_lt_add_left y _)⟩
  suffices χ i = grades (pt s.cuts k+j) ∧
      Signal (s.session n x) (pt s.cuts k+j) i from this.2
  induction j with
  | zero => exact ⟨f,g⟩
  | succ j ih =>
    rw [← Nat.add_assoc]
    have t : pt s.cuts k+j < tip s.cuts k := by omega
    obtain ⟨j₁,_,w,z⟩ := b (pt s.cuts k+j+1) (Nat.zero_le _) (by omega)
    obtain ⟨d,d'⟩ := ih (Nat.le_of_succ_le y)
    have e := turn v a r p h (Nat.le_add_right _ _) t d w d' z
    subst j₁
    exact ⟨w,z⟩

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
