import Rank2.Internal.RouteMap

/-! Build all fourteen tours and initialize their two expansion
trees. Each initial parent is the appropriate seed endpoint. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {v k : Fin m} {s : Names m} {S : Code D (Plan.Sites m)}

def plans (P : Code D (Data d m)) (S : Code D (Plan.Sites m)) : Code D (Plan.WireP m) :=
  .pair (mask P)
    (.pair (.pair (.pair S (.tab (partner S))) (.tab (schedule P S)))
      (.tab (fun u => .tab (fun _ => S.atIdx (index u)))))

def plansW (m : ℕ) :=
  Fintype.card Tag*(19+2)+Fintype.card Key*(scheduleW m+2)+2*(m*(2+2)+2)

def roots (T : Ticket m) : Parents m := fun u _ => T.root u

theorem View.plans_ok (hv : View g b h P X z (leaves k) v W) (hs : Cost g S X s 0 0)
    (hd : Draft W (leaves k) s) (hp : Prime W (leaves k)) :
    ∃ T, T.sites = s ∧ T.Valid W (leaves k) ∧
      Cost g (plans P S) X (Plan.pack k T (roots T)) (plansW m) (peak h) := by
  choose a c ht hh using hv.schedule_ok hs hd hp
  let T : Ticket m := ⟨s,a,c⟩
  have he := Cost.table (I := Tag) (B := AddrV m)
    (p := partner S) (v := mate s) (partner_ok hs)
  have hg := Cost.table (I := Key) (B := Ride.Log m)
    (p := schedule P S) (v := fun r => (a r,c r)) hh
  have hr := Cost.table (I := Bool) (B := Track m) (v := roots T)
    (p := fun u => .tab (fun _ => S.atIdx (index u)))
    (fun u => Cost.table (B := AddrV m) (v := roots T u)
      (p := fun _ => S.atIdx (index u)) (fun _ => hs.get _))
  rw [Fintype.card_fin,Fintype.card_bool] at hr
  exact ⟨T,rfl,ht,(hv.mask_ok.pair (((hs.pair he).pair hg).pair hr)).weaken
    (by unfold plansW; omega) (by unfold peak; omega)⟩

end Rank2.Internal.Star.Panel
