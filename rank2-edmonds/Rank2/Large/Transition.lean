import Rank2.Large.Invariant

/-! One transition of the two-counter process. The searched state
is committed even when the last tested group fails. Deferred work
is the difference of monotone charges. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq C] [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
variable {x' : Fin m → K} {o : Option (Finset (Fin m))}

abbrev Branch (m q : ℕ) (I J C U B : Type) := View m I J C U × Slots m q J B × Bool

def dispatch (P : Program d m s q c I J C U B) (M : Label m C)
    (v : View m I J C U) (r : Slots m q J B) :
    Option (Finset (Fin m)) → Flow (Desk d m s q I J C U B)
      (Desk d m s q I J C U B) (Branch m q I J C U B)
  | none => .ret (v,r,false)
  | some W => (slide P M v r W).map fun u => (u.1,u.2,true)

def transition (P : Program d m s q c I J C U B) (M : Label m C)
    (v : View m I J C U) (r : Slots m q J B) :
    Flow (Desk d m s q I J C U B) (Desk d m s q I J C U B) (Branch m q I J C U B) :=
  (inspect P v r).bind fun u => dispatch P M v u.1 u.2


theorem dispatch_ok (he : Equipped P M g b z D A)
    (h : State P M g b D A i j x t y) (hj : j < P.steps) (hy : y.Next y')
    (hs : y'.Sound P g b D t) (hr : Result P M g b D i j x t y' x' o) :
    ∃ t' y'' f, Next t t' y' y'' ∧ Decision P M g b D A i j x' t' y'' f ∧
      Flow.Holds (dispatch P M t.toView y'.slots o) (height g)
        (desk P z D i x' t y') (desk P z D i x' t' y'') (t'.toView,y''.slots,f)
        (P.checkCost + P.rollCost + credit P t t' y' y'') (max (P.checkPeak b) (P.rollPeak b)) := by
  cases o with
  | none =>
    refine ⟨t,y',false,.refl _ _,h.pay hy hs hr,?_⟩
    rw [dispatch]
    exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | some W =>
    rw [Result] at hr
    obtain ⟨t',y'',hn,hw,h₁,h₂,h₃⟩ := slide_ok he h.controls hs hr.1 x'
    exact ⟨t',y'',true,hn,h.move hj (hy.trans hn.log) hr.2 hw h₁ h₂,
      h₃.map fun u => (u.1,u.2,true)⟩


theorem transition_ok (he : Equipped P M g b z D A)
    (h : State P M g b D A i j x t y) (hj : j < P.steps) :
    ∃ x' t' y' f, Next t t' y y' ∧ Decision P M g b D A i j x' t' y' f ∧
      Flow.Holds (transition P M t.toView y.slots) (height g)
        (desk P z D i x t y) (desk P z D i x' t' y') (t'.toView,y'.slots,f)
        (nextCost P + credit P t t' y y') (nextPeak P b) := by
  obtain ⟨y',x',o,hn,hy,hr,h₁⟩ := inspect_ok he h.controls h.log h.position h.steps
  obtain ⟨t',y'',f,hk,hd,h₂⟩ := dispatch_ok he h hj hn hy hr
  have ht : Next t t y y' := ⟨.refl _,hn⟩
  have heq := credit_join P ht hk
  rw [credit,P.control_self,Nat.zero_add] at heq
  have h₃ := Flow.Holds.bind
      (f := fun u : Slots m q J B × Option (Finset (Fin m)) => dispatch P M t.toView u.1 u.2) h₁ h₂
  refine ⟨x',t',y'',f,ht.trans hk,hd,Flow.Holds.weaken h₃ ?_ le_rfl⟩
  rw [add_add_add_comm,heq]
  exact le_rfl

end Rank2.Large.Trial
