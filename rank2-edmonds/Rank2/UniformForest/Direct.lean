import Rank2.UniformForest.RootSweep

/-! Totalized independent calls with a common representation of the
result. Only the option table and the final pass over its bits survive
at runtime. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}


namespace Direct

variable {V : Fin m → Type} {F : ∀ i, Select A (V i)}
    {view : ∀ i, α → V i}

abbrev spot (m : ℕ) := Function.Embedding.refl (Fin m)
abbrev Boxes (m : ℕ) (α : Type) := Jobs.Batch (spot m) α
abbrev plain (m : ℕ) (α : Type) := Marks.VectorAt (spot m)
  (fun _ (_ : Option α) => True) none

def draw (view : ∀ i, α → V i) (i : Fin m) (x : {_t : Option α // True}) :=
  x.val.map (view i)

def result (view : ∀ i, α → V i) (z : Boxes m α) (i : Fin m) :=
  view i (z.val i)

@[macro_inline] def mark {p : Select A I} {v : α → I}
    (z : FF' p v c b) : Marks p.attempt
      (fun a : {_t : Option α // True} => a.val.map v) c (b+1) where
  run h y :=
    let t := (attempted z).run h y
    ⟨⟨t.val,True.intro⟩,t.work,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨_,ht,hp⟩ := (attempted z).ok h hx
    exact ⟨_,ht,hp⟩
  same h g y :=
    ⟨Subtype.ext ((attempted z).same h g y).1,((attempted z).same h g y).2⟩

theorem full (m : ℕ) : Jobs.Occupies (spot m) (fun _ => true) :=
  fun i => ⟨fun _ => ⟨i,rfl⟩,fun _ => rfl⟩

@[macro_inline] def first (f : ∀ i, FF' (F i) (view i) c b) :
    Marks (Flow.collect (fun i => (F i).attempt))
      (fun x : plain m α => Marks.VectorAt.view (draw view) x) c (m*(b+1+1+1)+1) :=
  Marks.complete (none : Option α) (jobs:=fun i => (F i).attempt)
    (draw:=draw view) (read:=some) (fun i => mark (f i)) (by
      intro i j
      simp [spot])

theorem ready (x : plain m α) :
    (Jobs.check (fun _ => true) x.data).val = true ↔
      ∀ i, (Marks.VectorAt.view (draw view) x i).isSome := by
  refine (Jobs.checked (full m) x.data).val.trans ?_
  simp [Marks.VectorAt.view,Marks.VectorAt.atJob,draw]

@[macro_inline] def box (view : ∀ i, α → V i) (x : plain m α)
    (h : ∀ i, (Marks.VectorAt.view (draw view) x i).isSome) :
    Boxes m α := ⟨x.data, fun i => by
      simpa [Marks.VectorAt.view,Marks.VectorAt.atJob,draw] using h i⟩

theorem can_read (view : ∀ i, α → V i) (x : plain m α)
    (h : ∀ i, (Marks.VectorAt.view (draw view) x i).isSome) :
    result view (box view x h) =
      fun i => (Marks.VectorAt.view (draw view) x i).get (h i) := by
  funext i
  simp [result,box,Jobs.Batch.val,Marks.VectorAt.view,Marks.VectorAt.atJob,draw]

open UniformDense in
@[macro_inline] def together (f : ∀ i, FF' (F i) (view i) c b) :
    FF' (Flow.assured F) (result view) c (m*(b+3)+51*m+16) := by
  unfold Flow.assured
  refine FF'.pad ((first f).play.bind (b':=2+sweepW m 42+1) ?_) ?_
  · intro x
    have ht := Jobs.checked (full m) x.data
    refine FF'.charge (Jobs.check (fun _ => true) x.data)
      ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩ ?_
    letI : Decidable (∀ i, (Marks.VectorAt.view (draw view) x i).isSome) :=
      Fintype.decidableForallFintype
    refine FF'.byTag _ (ready (view:=view) x) (fun h => ?_) (fun _ => FF'.fail.pad)
    rw [←can_read view x h]
    exact FF'.label (view:=result view) (box view x h)
  · unfold sweepW
    rw [show b+1+1+1 = b+3 from rfl]
    omega

end Direct
end Queue
end Rank2.UniformForest
