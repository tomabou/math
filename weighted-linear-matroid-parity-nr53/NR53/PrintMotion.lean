import NR53.PrintSync
import NR53.LedgerMove

/-! All numerical motions preserve the equality of the stored matrix with the underlying physical matrix. -/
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
variable (g : Genuine A (fun i => a i.val) (readTree m t) J S l (key,x,c) d₀)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include g h lim
local notation "E" => readTree m (tree Z)

local notation "O" => transport ((Z,x,c,l),d₀)

theorem genuine_move :
    Change (t:=t) G A a J S key O.1.1 ∧ Genuine A W E J S l (O.1.1.2.1,O.1.2,c) O.2 := by
  obtain ⟨n,τ,C,s,q,r,u,e₀⟩ := g.shared
  have y := changed b v g.ready h lim
  have k : Indexed τ (prepare Z) d₀ := u.adjust q.filed v
  have e := k.cross (show Filed τ C s (prepare Z) from q.filed.adjust v)
    (prepared b v g.ready h lim) (commitment b v g.ready h lim).2
  refine ⟨y,light_send b v g.ready h lim g.sparse,y.again,n,τ,C,s,
    recorded b v g.ready h lim q,?_,e,⟨e₀.fields,e₀.axes,e₀.pair⟩⟩
  rw [show (O.1.1.2.1,O.1.2,c).1.1.1.1.1.2 = key.1.1.1.1.2 from congrArg Prod.snd y.size]
  exact r.reset (N:=E) (fun _ => rfl)

end NR53.Branched
