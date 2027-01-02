import NR53.ReelFold
import NR53.ReelIndex

/-! Linear-time duplicate removal for single indices and pairs of indices. Only two reads and two writes are needed for the membership grid. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable [DecidableEq X] {key : X → ℕ × ℕ}
def known (key : X → ℕ × ℕ) (l : List X) : Mem (Mem Bool) :=
  fun i j => decide ((i,j) ∈ l.map key)

omit [DecidableEq X] in
theorem known_cons (key : X → ℕ × ℕ) (l : List X) (x : X) :
    known key (x::l) = store2 (known key l) (key x).1 (key x).2 true := by
  funext i j
  by_cases a : i = (key x).1 <;> by_cases b : j = (key x).2 <;>
    simp [known,store2,store,a,b,Prod.ext_iff]

theorem paid_dedup {l : I → List X} {a : I → Z} {x : X}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image x id (l i)) T)
    (zero : Fixed F (fun _ : Z => x)) (cost : Fixed F key) (inj : Function.Injective key) :
    Paid F a (fun i => image x id (l i).dedup) T := by
  let s := fun (l : List X) => (known key l,image x id l.dedup)
  have init : Paid F a (fun _ => s []) T :=
    ((((Fixed.bit false).empty.empty).pair (fixed_nil zero)).paid _ h).congr (fun _ => by
      simp [s];funext i j;simp [known])
  suffices Paid F a (fun i => s (l i)) T from this.snd
  refine linear (r := fun _ => s) h cap data init ?_
  let u := Fixed.var (F := F) (X := Z × X × Mem (Mem Bool) × Data X)
  let m := u.snd.snd.fst
  let v := u.snd.snd.snd
  let k := u.snd.fst.seq cost
  let row := m.get k.fst
  let fill := m.put k.fst (row.put k.snd (.bit true))
  let add := (row.get k.snd).branch v (fixed_push u.snd.fst v)
  apply ((fill.pair add).paid _ (fun _ => le_rfl)).congr
  intro j
  have e : known key (back j) (key (current j)).1 (key (current j)).2 =
      decide (current j ∈ back j) := by
    simp [known,List.mem_map,inj.eq_iff]
  simp only [s,known_cons,store2,id_eq,e]
  by_cases b : current j ∈ back j
  · simp [b,List.dedup_cons_of_mem]
  · simp [b,List.dedup_cons_of_notMem,image_cons]

end NR53.Reel
