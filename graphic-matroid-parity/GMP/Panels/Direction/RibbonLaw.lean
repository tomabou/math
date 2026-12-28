import GMP.Panels.Direction.Realized
import GMP.Panels.ForcedVisible

/-! **Common color inside a shell.** All descending standard exits in the same
unspent shell are alive together. Consecutive stages have a private coefficient
one, and every entering arrow away from the first stage comes from the previous
stage. Hence every exit inherits the first color. -/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}



theorem within_mouth (live : B.sense false r) (mouth : h.Mouth J r) :
    B.count (.inl J) = 0 := by
  obtain ⟨d,read,grp⟩ := mouth
  have free := ((B.at_draft read).mp live).2 J grp |>.1
  exact Nat.eq_zero_of_not_pos fun pos => free ⟨pos,.inl rfl⟩

theorem mouth_on (idle : B.count (.inl J) = 0) (mouth : h.Mouth J r) :
    B.sense false r := by
  obtain ⟨d,read,grp⟩ := mouth
  rw [B.at_draft read,usable,grp,B.at_shell,idle]
  exact ⟨d.live.2.1,fun p => p.1.ne' idle,fun x _ => B.vacant_permits idle x⟩

theorem directed (l : B.sense false r) (m : B.sense false w)
    (eq : h.rank r = h.rank w + 1) :
    (B.view false).virtual.A r w = B.table (h.upperPort (h.token r)) (h.lowerPort (h.token w)) := by
  change (B.view false).entry (h.token r) (h.token w) = _
  rw [Scene.entry,ite_eq_left ⟨l,m,eq⟩]
  rfl

theorem goes_down (old : h.base J.val ≤ i) (up : h.Low J (i+1) r)
    (nz : (B.view false).virtual.A r w ≠ 0) : h.Low J i w := by
  obtain ⟨on,_,lev,hit⟩ := B.display nz
  rw [up.2.1] at lev
  obtain ⟨d,read,g,v,_⟩ := up.facts
  have idle := within_mouth on up.1
  have gap : B.count (.inl J)+1 < d.step := by omega
  rw [Scene.top_inlet (e := h.token r) read up.2.2,g,B.private_contact gap] at hit
  exact h.low_of_contact (e := h.token w) (Nat.succ.inj lev.symm) (by omega : 1 < d.step) hit

theorem connects (on : B.sense false r) (up : h.Low J (i+1) r)
    (below : h.Low J i w) : (B.view false).virtual.A r w ≠ 0 := by
  obtain ⟨d,read,g,v,_⟩ := up.facts
  obtain ⟨e,read',g',v',_⟩ := below.facts
  have idle := within_mouth on up.1
  have ne := e.live.2.1
  have gap : B.count (.inl J)+1 < d.step := by omega
  have ok := d.live
  rw [g] at ok
  have lev : h.rank r = h.rank w+1 := by rw [up.2.1,below.2.1]
  rw [directed on (mouth_on idle below.1) lev, Scene.top_inlet (e:=h.token r) read up.2.2,g,
    B.private_contact gap,Scene.bottom_outlet (e:=h.token w) read' below.2.2,g', show e.step = d.step-1 by omega,
    h.input_one ok (by omega)]
  exact (one_ne_zero : (1:Bit) ≠ 0)

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}



theorem canonical (low : h.Low J d r) (small : h.base J.val ≤ i) (below : i ≤ d) :
    h.Low J i (h.loc (.inl J) (i+1-h.base J.val) false none) := by
  obtain ⟨u,read,grp,lvl,_⟩ := low.facts
  have ok := u.live
  rw [grp] at ok
  let j := i+1-h.base J.val
  have lv : h.present (.inl J) j := ⟨ok.1,by omega,by have := ok.2.2; omega⟩
  have ready : h.readyAt (.inl J) j false := ⟨lv,by simp⟩
  have key : h.copy (.inl J) j none := trivial
  have floor := h.rank_bound r
  rw [low.2.1] at floor
  have gt : h.altitude (.inl J) j ≤ k+1 := by rw [altitude,h.peak_birth]; omega
  refine ⟨⟨_,h.loc_read ready key,rfl⟩, ?_,(Scene.descends_iff (h.loc_read ready key)).mpr ?_⟩
  · rw [h.loc_rank ready key,indexLevel,min_eq_left,altitude,h.peak_birth]
    · omega
    unfold inAltitude
    omega
  exact ⟨gt,h.loc_side lv key⟩

theorem low_min (low : h.Low J d r) : h.base J.val ≤ d := by
  obtain ⟨u,read,grp,lvl,_⟩ := low.facts
  have := u.live.2.1
  omega

noncomputable def firstRow (J : h.Peak) :=
  h.loc (.inl J) 1 false none

theorem first_valid (low : h.Low J d r) : h.Low J (h.base J.val) (firstRow J) := by
  have l := canonical low (le_refl _) (low_min low)
  rw [Nat.add_sub_cancel_left] at l
  exact l

noncomputable def tone (B : h.Bag) (J : h.Peak) :=
  B.tint (firstRow J)

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}



open Direction

theorem low_entry (l : B.sense false r) (r₀ : h.Low J d r) (w₀ : h.Low J d w) :
    Direction.incoming (B.view false).virtual r = Direction.incoming (B.view false).virtual w := by
  obtain ⟨u,read,grp,lvl,_⟩ := r₀.facts
  obtain ⟨v,see,grp',lvl',_⟩ := w₀.facts
  have both := mouth_on (within_mouth l r₀.1) w₀.1
  have index : u.step = v.step := by omega
  have eq : (B.view false).virtual.A r = (B.view false).virtual.A w := by
    funext i
    change (B.view false).entry (h.token r) (h.token i) =
      (B.view false).entry (h.token w) (h.token i)
    have premise : (B.view false).on (h.token r).row ↔ (B.view false).on (h.token w).row :=
      iff_of_true l both
    have rank : h.rank (h.token r).row = h.rank (h.token w).row := r₀.2.1.trans w₀.2.1.symm
    simp only [Scene.entry,premise,rank,Scene.top_inlet (e:=h.token r) read r₀.2.2,
      Scene.top_inlet (e:=h.token w) see w₀.2.2,grp,grp',index]
  exact funext fun i => by rw [Direction.incoming,Direction.incoming,eq]

theorem low_copy (r₀ : h.Low J d r) (w₀ : h.Low J d w) (alive : B.Alive r) :
    B.Alive w ∧ B.tint r = B.tint w := by
  have eq := low_entry (Alive.on alive) r₀ w₀
  have hits := incoming_has alive (d:=d) r₀.2.1
  rw [eq] at hits
  obtain ⟨z,live,hit⟩ := hits
  refine ⟨.up hit live,?_⟩
  exact (gamma_step (B:=(B.view false).virtual) (x:=r) (d:=d) r₀.2.1).trans
    ((congrArg (chi (B.view false).virtual d) eq).trans
      (gamma_step (B:=(B.view false).virtual) (x:=w) (d:=d) w₀.2.1).symm)

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}



open Direction

theorem low_ribbon (B : h.Bag) (low : h.Low J d r) :
    (B.Alive r ↔ B.Started (.inl J)) ∧ (B.Alive r → B.tint r = B.tone J) := by
  obtain bound := low_min low
  induction d, bound using Nat.le_induction generalizing r with
  | base =>
    obtain ⟨u,read,grp,lvl,_⟩ := low.facts
    refine ⟨⟨fun a => ⟨r,a,u,read,grp,by omega⟩,?_⟩,fun a => (low_copy low (first_valid low) a).2⟩
    intro start
    obtain ⟨w,live,lo⟩ := start.first_low
    exact (low_copy lo low live).1
  | succ d le ih =>
    constructor
    · constructor
      · intro live
        obtain ⟨w,alive,hit⟩ := incoming_has live (d:=d+1) low.2.1
        exact (ih (goes_down le low hit)).1.mp alive
      intro start
      have step := canonical low le (Nat.le_succ d)
      have alive := (ih step).1.mpr start
      have on := mouth_on (within_mouth (Alive.on alive) step.1) low.1
      exact .up (connects on low step) alive
    intro live
    exact parent_color (B:=(B.view false).virtual) (x:=r) (d:=d+1) low.2.1 live
      fun w event => (ih (goes_down le low event.2)).2 event.1

theorem Started.low (start : B.Started (.inl J)) (low : h.Low J i r) :
    B.Alive r :=
  (B.low_ribbon low).1.mpr start

theorem Alive.from_low (live : B.Alive r) (low : h.Low J i r) :
    B.Started (.inl J) :=
  (B.low_ribbon low).1.mp live

theorem Alive.color_low (live : B.Alive r) (low : h.Low J i r) :
    B.tint r = B.tone J :=
  (B.low_ribbon low).2 live

end GMP.Panels.FrozenChart.Bag
