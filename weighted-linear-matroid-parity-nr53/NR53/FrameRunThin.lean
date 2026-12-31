import NR53.FrameRunApply
import NR53.UncutThin

/-! Project only the opaque reference in each frame. Every numerical field is identical even at the missing-frame sentinel. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast.Frozen
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}
variable {v : Ranges}
open Phys.Uncut

def skim (r : Mem (Data F)) := fun i => thinData (r i)

theorem thin_fetch (r : Mem (Data F)) (y : Bank F) (i j k : ℕ) :
    fetch (skim r) y i j k = thinFrame (fetch r y i j k) := by
  unfold fetch
  split <;> rfl

theorem thin_stack (r : Mem (Data F)) (y : Bank F) (i : ℕ) :
    stack (skim r) y i = thinPile (stack r y i) := by
  unfold stack
  split
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    exact thin_fetch _ _ _ _ _
  rfl

def projected (q : Cache F) : Parts F :=
  let x := q.1.1.1
  let r := thinData (x.data 0)
  ((bank q,tab r x.count (fun i => thinData (x.data i))),r,extent q,speed q)

theorem projected_refs (q : Cache F) : borrow (projected q) = skim (refs q) := by
  funext i
  simp only [borrow,projected,skim,refs,pack,tab]
  by_cases h : i < extent q <;> by_cases e : i < q.1.1.1.count <;> simp [h,e]

theorem fixed_thin {X : Type} {f : X → Data F} (h : Fixed F f) :
    Fixed F (fun x => thinData (f x)) :=
  h.fst.pair (h.snd.fst.pair ((Fixed.lit 0).empty.empty.pair h.snd.snd.snd))

theorem pay_projected (a : ι → Cache F) :
    Paid F a (fun i => projected (a i)) (fun i => cost (a i)) := by
  have b : Budget (fun i => cost (a i)) := fun _ => time_pos _
  have z := Fixed.var (F:=F) (X:=Cache F)
  have f := Restitch.Slim.fix_records z.fst.fst.fst
  have y := Fixed.var (F:=F) (X:=Cache F × ℕ)
  have r := fixed_thin (fix_data z.fst.fst.fst (.num 0))
  have d := f.payTab r (fixed_thin (fix_data y.fst.fst.fst.fst y.snd)) a b (fun _ => (time_room _).1)
  exact ((pay_bank a).pair d).pair ((r.paid a b).pair (pay_pack a).snd.snd)

/-! A permanently retained, projected stack with the same lookup bound as the original. -/
theorem build_thin (a : ι → Cache F) :
    Paced F a (fun i j => thinPile (stack (refs (a i)) (locked (a i)) j))
      (fun i => cost (a i)) (fun i => speed (a i)) := by
  refine ((pay_projected a).paced _).seq ?_
  refine Paced.install (schema F) (fun i => projected (a i)) ?_
    (fun i => size_le (a i)) (fun _ => le_rfl)
  have v := make_stack (fun j : ι × ℕ => (locked (a j.1),j.2))
    (fun j => borrow (projected (a j.1)))
  exact v.congr (by intro j;rw [projected_refs,thin_stack])

theorem thin_towers (a : ι → Input F) (g : ∀ i, Good (a i).1 (a i).2) :
    Paced F (fun i => cache (a i).1 (a i).2) (fun i j => thinPile ((a i).1.towers j))
      (fun i => timing (a i)) (fun i => logFactor (a i).2.1.1) := by
  refine (build_thin (fun i => cache (a i).1 (a i).2)).congr ?_
  intro i
  rw [stack_eq (g i),(g i).pile_eq]

end NR53.Branched.Refill.Fast.Frozen
