import Rank2.UniformForest.Compact
import Rank2.UniformForest.Panels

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

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}


@[macro_inline] def real (a : Columns e) : Run (Fintype I) :=
  let t := Compact.build (fun i => some (a.slots.get i))
  have he : t.run.val = List.ofFn a.slots.get := by
    rw [(Compact.valid _).val]
    simp [List.finRange]
    rfl
  let s : Finset I := ⟨t.run.val,by
    change t.run.val.Nodup
    rw [he]
    exact List.nodup_ofFn.mpr a.order.get.1⟩
  let inst : Fintype I := ⟨s, by
    intro i
    change i ∈ t.run.val
    rw [he,List.mem_ofFn]
    exact a.order.onto i⟩
  ⟨inst,t.run.work+16,t.run.peak⟩

theorem real_ok (a : Columns e) :
    Post (real a) (a.slots.size*192+32) 0 (fun _ => True) := by
  have h := Compact.valid (fun i => some (a.slots.get i))
  exact ⟨trivial,Nat.add_le_add_right h.work 16,h.peak⟩

end Queue
end Rank2.UniformForest
