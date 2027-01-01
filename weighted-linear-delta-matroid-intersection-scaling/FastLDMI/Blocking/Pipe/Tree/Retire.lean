import FastLDMI.Blocking.Pipe.Tree.Manifest

/-! Lifting slot manifests through a group retirement. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

theorem Manifest.retire (h : Manifest p (ll++rr) c n items)
    (a : Placed p b (ll++[X])) (f : Placed b c rr) (l : b ≤ n) :
    Manifest p (ll++[X]) b n (Record.retire X b :: items) := by
  have x := a.limits X (by simp)
  refine ⟨List.pairwise_cons.mpr ⟨?_,h.separate⟩,?_,?_,?_⟩
  · intro e m
    rcases h.fresh a f e m with s|s
    · exact .inr s
    exact .inl (x.2.trans s)
  · intro e m
    rcases List.mem_cons.mp m with rfl|s
    · exact ⟨x.1,x.2.trans l⟩
    exact h.limits _ s
  · intro e m u
    rcases List.mem_cons.mp m with rfl|s
    · exact ⟨X,by simp,b,le_rfl,rfl⟩
    obtain ⟨Y,y,t,z,rfl⟩ := h.prior _ s (u.trans_le f.proper)
    rcases List.mem_append.mp y with v|v
    · exact ⟨Y,List.mem_append_left _ v,t,f.proper.trans z,rfl⟩
    exact (u.not_ge (f.limits Y v).1).elim
  intro Y m
  rcases List.mem_append.mp m with s|s
  · obtain ⟨t,z,v⟩ := h.holds Y (List.mem_append_left _ s)
    exact ⟨t,f.proper.trans z,.tail _ v⟩
  obtain rfl := List.mem_singleton.mp s
  exact ⟨b,le_rfl,.head _⟩

theorem Manifest.ask (h : Manifest p ll (b+2) n items)
    (a : Placed p b ll) (l : b+2 ≤ n) (u v : Fin N) :
    Manifest p ll b n (Record.ask ⟨ll,u,v,b⟩ :: items) := by
  let e := Record.ask (K:=K) ⟨ll,u,v,b⟩
  refine ⟨List.pairwise_cons.mpr ⟨?_,h.separate⟩,?_,?_,?_⟩
  · intro w m
    by_cases q : w.beginAt < b+2
    · obtain ⟨Y,y,t,_,rfl⟩ := h.prior w m q
      exact .inr (a.limits Y y).2
    exact .inl (le_of_not_gt q)
  · intro x m
    rcases List.mem_cons.mp m with rfl|s
    · exact ⟨a.proper,l⟩
    exact h.limits _ s
  · intro x m y
    rcases List.mem_cons.mp m with rfl|s
    · exact (Nat.lt_irrefl b y).elim
    obtain ⟨X,r,d,z,rfl⟩ := h.prior _ s (by omega)
    exact ⟨_,r,d,by omega,rfl⟩
  intro X m
  obtain ⟨d,y,t⟩ := h.holds X m
  exact ⟨d,by omega,.tail _ t⟩

end
end FastLDMI.Blocking.Tree
