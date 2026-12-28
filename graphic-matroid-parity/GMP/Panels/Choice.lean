import GMP.Panels.Resolve

/-!
# Correctness and cost of a single replacement

The interval length is charged for each selected step. Its other
copies become unavailable in the same commitment.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell

variable {S R : Type} {n : ℕ} {E : Staged S} {F : Funds S} {N : Names n R} {B : Board R}
  {w : Window (Fin n)} {b : Book} {xs : List (Fin n)}
  {h : ℕ} {x y : Fin n} {s : S}

def Book.sizeOfList (b : Book) (x : ℕ) :=
  if (b.info x).kind < 3 then 0 else b.count x

def Chosen (b : Book) (x : Fin n) (xs : List (Fin n)) (y : Fin n) : Prop :=
  if (b.info x.val).kind < 3 then y = x else y ∈ permitted b.2 xs

def expense (F : Funds S) (h : ℕ) (b : Book) (x : Fin n) :=
  (4*F.price+33)*b.sizeOfList x.val+24+F.price*h

/-- Output arrays, preserved adjacent minors and one actual global id. -/
structure Resolved (F : Funds S) (N : Names n R) (B : Board R) (h : ℕ) (b : Book)
    (s : S) (w : Window (Fin n)) (x : Fin n) (xs : List (Fin n))
    (t : Run ((Book × S) × ℕ)) : Prop where
  unchanged : t.1.1.1 = b
  charge : Charge F s t.1.1.2 t.2 (expense F h b x)
  choice : ∃ y : Fin n, t.1.2 = y.val ∧ Chosen b x xs y ∧
    Window.Fits B.A N h w (N.actual y)

/-- Layout facts about the local ordered interval. -/
structure Shelf (E : Staged S) (F : Funds S) (N : Names n R) (B : Board R) (h : ℕ)
    (b : Book) (w : Window (Fin n)) (x : Fin n) (xs : List (Fin n)) : Prop where
  simple : b.simple x.val → N.actual x = N.unit x
  shape : ¬ b.simple x.val → b.row x.val = true → w.1 < h
  lists : ¬ b.simple x.val → b.Lists x xs
  ready : ¬ b.simple x.val → ∃ (G : Funds S) (T : Fin n → R → Bit),
    Primed E F G h (w.form (b.row x.val)) ∧
    Triangular B.A N (b.row x.val) x (permitted b.2 xs) T ∧
    SupportedList E.entry G N B (w.form (b.row x.val)) (permitted b.2 xs) T

theorem Shelf.resolve (h₀ : Shelf E F N B h b w x xs)
    (ok : F.valid s) (adj : Window.Fits B.A N h w (N.unit x)) :
    Resolved F N B h b s w x xs (Commit.resolve E ((b,s),x.val,w.numbers)) := by
  by_cases simple : b.simple x.val
  · rw [resolve_direct E simple]
    refine ⟨rfl,(Charge.refl ok).pad ?_,x,rfl,?_,adj.same (h₀.simple simple)⟩
    · unfold expense
      dsimp only
      omega
    · unfold Chosen
      unfold Book.simple at simple
      rw [ite_eq_left simple]
  obtain ⟨G,T,warm,tri,cells⟩ := h₀.ready simple
  obtain ⟨prepared,fee⟩ := warm.load _ ok
  have ls := h₀.lists simple
  have good := adj.present (h₀.shape simple)
  have seed := tri.seed (Face.recode N.atFlag (w.form (b.row x.val)))
    (Window.side _ _) good
  have find := search_list prepared ls.listed cells seed 0
  obtain ⟨keep,charged,y,output,earliest⟩ := find
  rw [resolve_exit E simple,ls.length]
  refine ⟨?_,?_,y,output,?_,adj.replace tri earliest⟩
  · dsimp only
    exact Prod.ext rfl keep
  · obtain ⟨valid,save⟩ := warm.forget _ charged.valid
    refine ⟨valid,?_⟩
    have cost := charged.cost
    rw [warm.price] at cost
    unfold expense Book.sizeOfList
    unfold Book.simple at simple
    rw [ite_eq_right simple,ls.length]
    dsimp only at fee cost save ⊢
    omega
  · unfold Chosen
    unfold Book.simple at simple
    rw [ite_eq_right simple]
    exact earliest.mem

end GMP.Panels.Commit
