import GMP.Tiered.Machine
import GMP.NearCost.Price

/-! # Size, admissibility and setup work of each orientation -/

namespace GMP.Tiered

open GMP.Cost GMP.Near.Fixed GMP.Near.Engine
open GMP.Panels GMP.Panels.FrozenChart

attribute [local irreducible] Near.Stage.build

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names

variable {n m k cap c extra : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {f : Bool} {u : Near.Contact.Base} {cs : Cluster.Store} {P : Tour.Points} {x : Batch 4}

attribute [local irreducible] FrozenChart.pack Time.size Capped.cap


structure Built (f : Bool) (h : FrozenChart G s t k a) (u : Near.Contact.Base)
    (cs : Cluster.Store) (P : Tour.Points) (U : Plugs.Store) (cap c extra : ℕ)
    (x : Batch 4) : Prop where
  level : x.level = 2*k+1
  cuts : x.cuts = 96*(cap+1)
  extra : x.extra = extra
  valid : Near.Stage.Valid f h a.rows u cs P U x.s x.r
  fits : Fits x c 0
  size : Near.Scale.Size x.s x.r m x.level c
  b_eq : x.b = cap+2

theorem Built.n_eq (out : Built f h u cs P U cap c extra x) : x.n = n := by
  obtain ⟨_,_,_,placed⟩ := out.valid
  exact placed.count

theorem side_spec (f : Bool) (c : ℕ) : ∃ A : ℕ, ∀ {n m k cap extra : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
    {L : Trail.Library} {u : Near.Contact.Base} {cs : Cluster.Store} {P : Tour.Points}
    {U : Plugs.Store},
    Budget.Shape n m k → Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
    cap = Capped.cap n k → Near.Contact.Context G s a.rows u cs P → P.size = Tour.room n m →
    Trail.Valid h L → Plugs.Materialized (k,L,h.pack.1.1) U → 100 ≤ c → extra ≤ c →
    let z := side f (((k,cap),cs),u,h.thinOrigin P,U)
    ∃ x : Batch 4, z.1 = (item x,u,h.thinOrigin P,U) ∧ Built f h u cs P U cap c extra x ∧
      z.2 ≤ A*m := by
  obtain ⟨K,build⟩ := Near.Stage.bounds f c
  obtain ⟨D,pre⟩ := tuneCode.bounded
  refine ⟨D+K+1,?_⟩
  intro n m k cap extra G s t a h L u cs P U sh lo eq ctx room lib stored enough ex
  have sd := NearCost.size sh lo
  rw [← eq] at sd
  have cuts : 96*(cap+1) ≤ c*Time.size n (2*k+1) := by
    rw [sd]
    exact Nat.mul_le_mul (by omega) (by omega)
  have scope := NearCost.scope sh lo enough cuts (d := 0) (C := extra) (by simpa using ex)
  obtain ⟨restore,valid,fit,size,amount⟩ :=
    build (x := (u,cs,P)) ctx room lib stored scope
  rw [sd] at restore valid fit size amount
  let w := Near.Stage.build f ((k,cap+2),(u,cs,P),h.pack.1.1,U)
  let x := Near.Stage.batch w.1 (2*k+1) (96*(cap+1)) extra
  refine ⟨x,?_,⟨rfl,rfl,rfl,valid,fit,size,?_⟩,?_⟩
  · simp only [side,Cost.bind,tuneCode.value,tune,group,organize,unpack,frame,thinOrigin,
      restore,item,x,Near.Stage.batch,w]
  · obtain ⟨_,_,_,placed⟩ := valid
    have nx : x.n = n := placed.count
    change Time.size x.n (2*k+1) = _
    rw [nx,sd]
  · have head := (pre (((k,cap),cs),u,h.thinOrigin P,U)).trans (Nat.le_mul_of_pos_right _ sh.pairs)
    simp only [side,Cost.bind,tuneCode.value,tune,group,organize,frame,thinOrigin,Nat.add_mul,
      Nat.one_mul] at head ⊢
    have := sh.pairs
    omega

end GMP.Tiered

/-! # Combined linear setup and restoration of shared data -/

namespace GMP.Tiered

open GMP.Cost GMP.Near.Fixed GMP.Near.Engine
open GMP.Panels GMP.Panels.FrozenChart

attribute [local irreducible] Near.Stage.build

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names

variable {n m k cap c extra : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {f : Bool} {u : Near.Contact.Base} {cs : Cluster.Store} {P : Tour.Points} {x : Batch 4}

attribute [local irreducible] FrozenChart.pack Time.size Capped.cap


attribute [local irreducible] side

theorem prepare_spec (c : ℕ) : ∃ A : ℕ, ∀ {n m k cap extra : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
    {L : Trail.Library} {u : Near.Contact.Base} {cs : Cluster.Store} {P : Tour.Points}
    {U : Plugs.Store},
    Budget.Shape n m k → Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
    cap = Capped.cap n k → Near.Contact.Context G s a.rows u cs P → P.size = Tour.room n m →
    Trail.Valid h L → Plugs.Materialized (k,L,h.pack.1.1) U → 100 ≤ c → extra ≤ c →
    let z := prepare (u,cs,cs,(k,cap),h.thinOrigin P,U)
    ∃ x y : Batch 4, z.1 = ((item x,item y),u,h.thinOrigin P,U) ∧
      Built true h u cs P U cap c extra x ∧ Built false h u cs P U cap c extra y ∧
      z.2 ≤ A*m := by
  obtain ⟨A,left⟩ := side_spec true c
  obtain ⟨B,right⟩ := side_spec false c
  refine ⟨A+B+1,?_⟩
  intro n m k cap extra G s t a h L u cs P U sh lo eq ctx room lib stored enough ex
  obtain ⟨x,a₁,b₁,c₁⟩ := left sh lo eq ctx room lib stored enough ex
  obtain ⟨y,a₂,b₂,c₂⟩ := right sh lo eq ctx room lib stored enough ex
  refine ⟨x,y,?_,b₁,b₂,?_⟩
  · simp only [prepare,Cost.bind,frame,divide,finish,a₁,a₂]
  simp only [prepare,Cost.bind,frame,divide,finish,a₁,Nat.add_mul,Nat.one_mul]
  have := sh.pairs
  omega

end GMP.Tiered
