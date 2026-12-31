import Rank2.UniformForest.Physical
import Rank2.OnlineBristle.Poll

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


variable [fi : Fintype I] {W₁ : Wire}
    {a₀ v₀ : ℕ} {idx : Select A (Bristle.Index Y)}

@[macro_inline] def cellsG (g : Guard (Y.nodes → Shelf (Both A W₁) m)) (phys : Unit → Fintype I) (f : Tracks O Y)
    (v : Ledger book) (t : Chart s c b) (e₀ : Columns e)
    (d : Flags Y U)
    (p₀ : ∀ i, EC (a₁ i ()) c k)
    (p₁ : ∀ i j, EC (z₁ i j) c w)
    (W₂ : Wire) (hw : W₂ = W₁)
    (u : Panels Y U g.spec c 2)
    (hc : 2*b+k+w+540 ≤ c) :
    FF' (Reserve.pollOn f book (s.pull .fst) e
      (Bank.pull .fst a₁) (Bank.pull .fst z₁)
      g.spec U) (Vote.view Y) c (512*(m+1)) := by
  subst W₁
  let a : Panels Y U g.spec c (1+w+1) :=
    fun j h => by
      let z := u j h
      exact ⟨z.slots,z.order,z.value,z.correct,
        fun i k => (z.read i k).mono le_rfl (by omega)⟩
  exact pollWith phys f v (t.pull EC.fst (by omega)) e₀ d a
    (k:=1+k+1) (fun i j => EC.fst.seq (p₁ i j))
    (fun i => EC.fst.seq (p₀ i)) (by omega)

variable {rows : Y.nodes → Shelf (Both A W₁) m}

@[macro_inline] def cells (phys : Unit → Fintype I) (f : Tracks O Y)
    (v : Ledger book) (t : Chart s c b) (e₀ : Columns e)
    (d : Flags Y U)
    (p₀ : ∀ i, EC (a₁ i ()) c k)
    (p₁ : ∀ i j, EC (z₁ i j) c w)
    (W₂ : Wire) (hw : W₂ = W₁)
    (u : Panels Y U rows c 2)
    (hc : 2*b+k+w+540 ≤ c) :
    FF' (Reserve.pollOn f book (s.pull .fst) e
      (Bank.pull .fst a₁) (Bank.pull .fst z₁)
      rows U) (Vote.view Y) c (512*(m+1)) :=
  Guard.call (P:=fun rows : Y.nodes → Shelf (Both A W₁) m =>
    Panels Y U rows c 2 →
    FF' (Reserve.pollOn f book (s.pull .fst) e
      (Bank.pull .fst a₁) (Bank.pull .fst z₁)
      rows U) (Vote.view Y) c (512*(m+1)))
    (fun g y => cellsG g phys f v t e₀ d p₀ p₁ W₂ hw y hc) rows u

@[macro_inline] def remoteWithG (source : Guard (Meso.Delay.Handler m n p a₀ × Code A (Meso.Delay.Held m n p a₀))) (phys : Unit → Fintype I)
    (depth : ℕ) (he : depth=a₀) (i : ℕ)
    (f : Tracks O Y) (v : Ledger book) (t : Chart s c b)
    (e₀ : Columns e) (d : Flags Y (Ballot.targets Y i))
    (p₀ : ∀ i, EC (a₁ i ()) c k) (p₁ : ∀ i j, EC (z₁ i j) c w)
    (x : OnlineDelay.Access source.spec.1 c v₀) (z : EC source.spec.2 c k)
    (g : FF' idx (OnlineBristle.indices Y) c (4100*(m+1)))
    (hc : 2*b+k+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) :
    FF' (OnlineShelf.pollOn source.spec.1 source.spec.2 s f book e a₁ z₁ idx (Ballot.targets Y i))
      (Vote.view Y) c (OnlineBristle.toll 4100 v₀ k 512*(m+1)) := by
  let physical := phys ()
  have hf : fi = physical := Subsingleton.elim _ _
  subst fi a₀
  letI := physical
  exact OnlineBristle.pollFF i t.layout x z t.forecast g
    (fun _ W hw u => cells phys f v t e₀ d p₀ p₁ W hw u hc) hh (by omega)
variable {device : Meso.Delay.Handler m n p a₀} {M : Code A (Meso.Delay.Held m n p a₀)}

@[macro_inline] def remoteWith (phys : Unit → Fintype I)
    (depth : ℕ) (he : depth=a₀) (i : ℕ)
    (f : Tracks O Y) (v : Ledger book) (t : Chart s c b)
    (e₀ : Columns e) (d : Flags Y (Ballot.targets Y i))
    (p₀ : ∀ i, EC (a₁ i ()) c k) (p₁ : ∀ i j, EC (z₁ i j) c w)
    (x : OnlineDelay.Access device c v₀) (z : EC M c k)
    (g : FF' idx (OnlineBristle.indices Y) c (4100*(m+1)))
    (hc : 2*b+k+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) :
    FF' (OnlineShelf.pollOn device M s f book e a₁ z₁ idx (Ballot.targets Y i))
      (Vote.view Y) c (OnlineBristle.toll 4100 v₀ k 512*(m+1)) :=
  Guard.call (P:=fun source : Meso.Delay.Handler m n p a₀ × Code A (Meso.Delay.Held m n p a₀) =>
    OnlineDelay.Access source.1 c v₀ → EC source.2 c k →
    FF' (OnlineShelf.pollOn source.1 source.2 s f book e a₁ z₁ idx (Ballot.targets Y i))
      (Vote.view Y) c (OnlineBristle.toll 4100 v₀ k 512*(m+1)))
    (fun a x z => remoteWithG a phys depth he i f v t e₀ d p₀ p₁ x z g hc hh)
    (device,M) x z

end Queue
end Rank2.UniformForest
