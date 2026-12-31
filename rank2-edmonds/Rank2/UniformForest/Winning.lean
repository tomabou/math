import Rank2.UniformForest.KeepSurvey

/-! Exact control outcome of the scatter in the source program.
Only the first qualifying item of each group is visible. -/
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

open Run

variable {x : A K}



open GroupWrite

section
variable [Fintype I] [Fintype J] [DecidableEq J] {owner : I → J}
    {ok : I → Prop} [DecidablePred ok] {r : I → Code A (Addr J)}
    {f₀ : I → Code A Flag}

omit [DecidableEq J] in
theorem identified (hi : Fintype.card I ≤ m) (v : J → Option I) (j : J) :
    Neutral h (lookup m j) (x,GroupWrite.codes v) (v j) := by
  have hp : Reads h ((Code.snd (A:=A) (B:=Directory J)).atIdx j) (x,GroupWrite.codes v)
      (encode (v j)) := ⟨rfl,rfl⟩
  refine (Scan.recover hp (fits hi _)).bind ?_
  rw [inverse]
  exact .label ..

theorem dispatched (l : List I) (hi : Fintype.card I ≤ m)
    (hr : ∀ i, Meets ((r i).run h x) (owner i) 12 0)
    (hf : ∀ i, Meets ((f₀ i).run h x) (decide (ok i)) 24 0) :
    Neutral h (along l m r f₀) x (winners owner ok l) := by
  have he := appliedAt (owner:=owner) (ok:=ok) (r:=r) (q:=f₀) (x:=x) (h₀:=h) hr hf l
  exact keep (F:=Flow.collect (GroupWrite.lookup (A:=A) (I:=I) (J:=J) m))
    (P:=GroupWrite.applyAll r f₀ l) (x:=x) (e:=GroupWrite.codes (winners owner ok l))
    (r:=winners owner ok l) id ⟨he.1,Nat.eq_zero_of_le_zero he.2.2⟩
    (Neutral.collect (f:=GroupWrite.lookup (A:=A) (I:=I) (J:=J) m)
      (u:=winners owner ok l) (fun j => identified (x:=x) (h:=h) hi (winners owner ok l) j))

end

open scoped Classical

noncomputable def winnersOf (a : Archive O) (H : Tracks O Y) :=
  winners (a.tail H) (a.escapes H) (serial a.itemKey)

noncomputable def selected (a : Archive O) (H : Tracks O Y) :
    Archive.Advice a H :=
  fun j => a.adviceAt H j (winnersOf a H j)

theorem send_routes (h : K → ℕ) (x : A K)
    (H : Tracks O Y) (a : Archive O) (hi : Fintype.card (Archive.Items a) ≤ m) :
    Neutral h (a.outgoing H) x (selected a H) := by
  refine (dispatched (A:=A) (h:=h) (x:=x) (serial a.itemKey) (owner:=a.tail H)
    (ok:=a.escapes H) (r:=fun i => .addr (a.tail H i)) (f₀:=a.check H) hi
    (fun _ => ⟨rfl,(by decide : 1 ≤ 12),le_rfl⟩)
    (Archive.checkAt h x a H)).bind ?_
  exact .label ..

end Queue
end Rank2.UniformForest
