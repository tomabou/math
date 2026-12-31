import Rank2.UniformForest.Inlet

/-! The full rebuild uses the identity injection, with no order table. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest Online
namespace Activation
open Rebuild
variable {A : Wire} {c d : ℕ}
    {M : Memory m p} {T : Task A d m p} {D : Sheet m}
    {E : Support m} {pins : Pointers E p} {a : Spots m p}
    {G : Kit d m} {r : Bank A (Line m) (Fin n)} {e : Fin n → Fin p}

theorem identity_col (p : ℕ) (j : Fin p) :
    Rebuild.map (id : Fin p → Fin p) (Fin.cast (Fintype.card_fin p).symm j) = j := by
  let e := Rebuild.map (id : Fin p → Fin p)
  have hs : StrictMono (fun i : Fin p => e (Fin.cast (Fintype.card_fin p).symm i)) :=
    fun _ _ h => monotone Function.injective_id h
  have hc : (Finset.univ : Finset (Fin p)).card = p := by simp
  have he := Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_univ _) hs
  have hf := Finset.orderEmbOfFin_unique hc (f:=id)
    (fun i => Finset.mem_univ _) strictMono_id
  exact congrFun (he.trans hf.symm) j

@[macro_inline] def fullInlet {s : Bank A (Line m) (Fin p)}
    (u : ∀ i j, EC (s i j) c b) :
    Inlet id s c b where
  size := p
  count := (Fintype.card_fin p).symm
  columns := id
  spec := fun i => (identity_col p i).symm
  read := fun i j => (u i j).adjust (by
    change s i j = s i (Rebuild.map id _)
    rw [identity_col])

def denseDesk (d m p : ℕ) : Desk (Rebuild.dense d m p) 4096 64 := by
  refine ⟨?_,?_,?_,?_,by decide⟩
  · emit_ec
  · emit_ec
  · emit_ec
  · unfold Rebuild.dense Rebuild.direct
    refine Reader.rebuilt ?_ ?_ ?_ ?_ (by decide)
    all_goals intros; emit_ec

end Activation
end Rank2.UniformForest
