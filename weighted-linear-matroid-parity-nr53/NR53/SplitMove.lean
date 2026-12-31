import NR53.SplitCosted
import NR53.PrintMotion

/-! The recorded history and the output tape agree on every axis after a W.5 movement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)

open Ordinary Packing
variable {l : Answer} {c : Addr} {x : Tableau F} {d₀ : IndexStack F}
variable (g : Full A (fun i => a i.val) (readTree m t) J S l (key,x,c) d₀)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include g h lim
local notation "E" => readTree m (tree Z)

open Phys
local notation "O" => advanceAll ((Z,x,c,l),d₀)

theorem retallied :
    Quotes.Exact key.1.1.1.1.1 (start (send Z).2.1 0) (retally Z x.2) := by
  obtain ⟨N,U,H,f₁,f₂,D₀,R,P,u,j,t,c⟩ := prepared b v g.ready h lim
  have l : key.1.1.1.1.1 = N := c.length
  let y := start (prepare Z) (extent Z)
  have e : Quotes.Exact N (start key 0) x.2 := by rw [← l];exact g.split
  have d := e.revalued (z':=y) rfl rfl (c.stacked (extent Z))
  change Quotes.Exact _ _ (Quotes.tune (key.1.1.1.1.1,
    (Quotes.revalue key.1.1.1.1.1 x.2 key.1.1.2 y).2,
    (Quotes.revalue key.1.1.1.1.1 x.2 key.1.1.2 y).1.1.1.1.2,(send Z).2.1.1.1.2))
  rw [l,Quotes.revalue_first]
  exact d.tuned rfl rfl

theorem full_move :
    Change (t:=t) G A a J S key O.1.1 ∧ Full A W E J S l (O.1.1.2.1,O.1.2,c) O.2 := by
  obtain ⟨a₀,m₀⟩ := genuine_move b v g.toGenuine h lim
  refine ⟨a₀,m₀.exact ?_⟩
  rw [show (transport ((Z,x,c,l),d₀)).1.1.2.1.1.1.1.1.1 = key.1.1.1.1.1
    from congrArg Prod.fst a₀.size]
  exact retallied b v g h lim

end NR53.Branched
