import FastLDMI.Audit.Sites.Zone
import FastLDMI.Audit.Sites.Terminal

/-!
The two wrappers only clear entries in their local row list. Every
restore address was previously registered from that same list. Thus
arbitrary data outside it affects neither the result nor the cost of
any masked or restored query.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Coat Arms.TJ.Shield
variable {D : Finset V} {u : V → V} {E : TF.Engine V K} {l : List V}
    {A : Site V K} {z : Pins V}

theorem Reads.wrap [Fintype V] (p : Reads s E) (l : List V) (D : Finset V)
    (t : (V → K) → ℕ → K → Measured K)
    (v : ∀ f g, (∀ i ∈ s, f i = g i) → t f = t g) :
    Reads s (wrapRows l D t E) := by
  intro f g e
  have a := Coat.clear_spec D f l
  have b := Coat.clear_spec D g l
  have y := p (drop (l.toFinset ∩ D) f) (drop (l.toFinset ∩ D) g) (fun i w => by
    simp only [drop,e i w])
  simp only [wrapRows,coverRows,a.1,a.2,b.1,b.2,y,v f g e]

def Guards (s : Finset V) (z : Pins V) := ∀ k i, z.owner k = some i → i ∈ s

theorem Guards.push (a : Guards s z) {i : V} (b : i ∈ s) (k : ℕ) :
    Guards s (register z i k) := by
  intro j r q
  by_cases e : j = k
  · subst j
    simp only [register,Function.update_self,Option.some.injEq] at q
    exact q ▸ b
  simp only [register,Function.update_of_ne e] at q
  exact a _ _ q

omit [DecidableEq V] [Field K] in
theorem Guards.read (a : Guards s z) (f g : V → K) (e : ∀ i ∈ s, f i = g i) :
    restore z f = restore z g := by
  funext j x
  cases y : z.owner j with
  | none => simp only [Coat.restore,y]
  | some v => simp only [Coat.restore,y,e _ (a _ _ y)]

variable [DecidableEq K]

theorem Guards.assign (a : Guards s z) (p : ∀ i ∈ l, i ∈ s) (xs : List V)
    (D : Finset V) (u : V → V) (A : Site V K) (E : TF.Engine V K) :
    Guards s (assignRows xs D u A E z l).result := by
  induction l with
  | nil => exact a
  | cons i l ih =>
    obtain ⟨b,q⟩ := List.forall_mem_cons.mp p
    rw [assignRows]
    dsimp only
    split
    · exact (ih q).push b _
    exact ih q

theorem Reads.finish [Fintype V] (p : Reads A.zone E) (e : ∀ i ∈ l, i ∈ A.zone)
    (D : Finset V) (u : V → V) (mask : ℕ → Bool) :
    Reads A.zone (finishRows l D u A E mask).result.api := by
  let y := wrapRows l (erased D u A.zone) (Coat.skip mask) E
  have q : Reads A.zone y := p.wrap _ _ _ (fun _ _ _ => rfl)
  have a : Guards A.zone (blankTable y.width l).result := by
    intro k i t
    cases t
  exact q.wrap l _ _ (a.assign e l D u A y).read

end FastLDMI.Audit.Sites
