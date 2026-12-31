import Rank2.Online.Bounds
import Rank2.OnlineBatch.Bank

/-! Pay for loop setup from the source cell visits, including when
individual callbacks perform no arithmetic. -/
set_option autoImplicit false
namespace Rank2.Online.Toll
open Large
variable {I α : Type} {A B C W : Wire} {m n s : ℕ} {p : Flow A B α}

theorem pre {r : Code W A} (hp : Toll p n) (hr : AtLeast r m) :
    Toll (p.pre r) (m+n) :=
  Toll.bind (Toll.exec () hr) (fun _ => hp)

theorem after {f : α → Code B C} (hp : Toll p n) (hf : ∀ i, AtLeast (f i) m) :
    Toll (p.post f) (n+m) :=
  Toll.bind hp (fun i => Toll.exec i (hf i))

theorem withData {f : Code W A} {g : α → Code (Both W B) C} (hp : Toll p n)
    (hf : AtLeast f m) (hg : ∀ i, AtLeast (g i) s) :
    Toll (p.withData f g) (m+n+s) :=
  Toll.after (Toll.keep (Toll.pre hp hf)) hg

theorem left (hp : Toll p n) (C : Wire) : Toll (p.left C) n :=
  Toll.weaken (Toll.withData hp (AtLeast.none _) (fun _ => AtLeast.none _)) (by omega)

theorem right (hp : Toll p n) (C : Wire) : Toll (p.right C) n :=
  Toll.weaken (Toll.withData hp (AtLeast.none _) (fun _ => AtLeast.none _)) (by omega)

variable [Fintype I] [DecidableEq I]

theorem shared {q : Flow (Both A W) (Both A W) α} (i : I) (hq : Toll q n) :
    Toll (Flow.shared i q) 1 := by
  rw [Flow.shared]
  refine Toll.weaken (Toll.withData (m:=2) hq ?_ (fun _ => AtLeast.none _)) (by omega)
  intro K _ _ h x
  exact le_rfl

omit [Fintype I] in
theorem queue {q : I → Flow A A α} (hq : ∀ i, Toll (q i) 1)
    (l : List I) (u : I → α) : Toll (Slots.queue q l u) l.length := by
  induction l generalizing u with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [Slots.queue,List.length_cons,Nat.add_comm]
    exact Toll.bind (hq i) (fun _ => ih _)

variable [Address I]

theorem many {q : I → Flow (Both A W) (Both A W) α} (hq : ∀ i, Toll (q i) n)
    (u : I → α) : Toll (Flow.many q u) (Fintype.card I) := by
  rw [Flow.many,across_eq,← Finset.card_univ,← length_ordered]
  exact queue (fun i => shared i (hq i)) _ _

theorem everyAll {q : I → Flow A A α} (hq : ∀ i, Toll (q i) 0)
    (u : I → α) : Toll (Flow.everyAll q u) (Fintype.card I) := by
  rw [Flow.everyAll,← Finset.card_univ,← length_ordered]
  generalize ordered (Finset.univ : Finset I) = l
  induction l with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [Flow.array,List.length_cons,← Nat.zero_add (l.length+1)]
    refine Toll.bind (hq i) (fun _ => Toll.bind ih (fun _ => Toll.note _ ?_))
    intro K _ _ h x
    exact le_rfl

end Rank2.Online.Toll
