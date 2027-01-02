import NR15.Tier.RcInterval
import NR15.Tier.MfPanel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw.Fast
open Matrix Finset Module Skew Substitute Substitute.Pool Wedge.Recover
open NR53.Recovery NR53.Branched
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Recovery.Mid.Fir
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n k v : ℕ} {δ : ℝ} {J : Type*} {T : J → ℝ}
  {B : Base V n} {D : V → Act F n} {d : Desk F} {u : Supply F}
  {Γ : V → Upper (Fin n)} {O : V → FamilyOut F (Fin n)}
  {U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {root : Fin n → Fin n} {s : Fin n → Bool}
  {solver : Book.Solver F} {C : ℕ}

open NR53.Recovery.Mid.Fir.Fast NR15.Tier.Track
variable {O₀ : V → FamilyOut F (Fin n)}
  {Q : V → Tagged F (Fin n) (Fin n)} {Δ : Finset (Fin n)}
  {b : Wedge.Ext F (Fin n → F)} {S : Set V}
  {w : V → Fin u.1.2.1} {m t : V → ℕ}


theorem fits (r : Arrival n u d B D Γ U O k s H root)
    (O₀ : V → FamilyOut F (Fin n)) :
    FitsArea (offers B D Γ U O₀) B.area := by
  refine ⟨?_,B.apart⟩
  intro g J x y z j m
  obtain ⟨X,w⟩ := z.2
  refine ⟨j,?_,rfl⟩
  rw [← r.zones]
  exact w.inside _ ((w.labels j).mpr ⟨j,m,rfl⟩)

theorem pick (y : Every (offers B D Γ U O₀) S Δ b)
    (h : ∀ g, NR15.Tier.Track.Sub (O₀ g) (O g)) :
    Every (offers B D Γ U O) S Δ b := by
  induction y with
  | empty => exact .empty
  | @more S i J J' x y z a e c _ tail =>
    obtain ⟨⟨w,v,l,t,u⟩,p⟩ := e
    exact .more a (x:=x) ⟨⟨w,v,(h i).sub l,t,u⟩,p⟩ c tail

theorem covers {L : V → Set (Fin n)}
    (e : Every Q S Δ b) (h : FitsArea Q L) :
    ∀ i ∈ Δ, ∃ g ∈ S, i ∈ L g := by
  induction e with
  | empty => exact fun _ v => (notMem_empty _ v).elim
  | @more S i J J' x y z a v c _ tail =>
    intro j w
    rcases mem_union.mp w with w|w
    · obtain ⟨k,t,g⟩ := h.localMask i J x y v j w
      exact ⟨i,a,Fin.ext g ▸ t⟩
    obtain ⟨g,t,s⟩ := tail _ w
    exact ⟨g,t.1,s⟩

theorem extract {L : V → Set (Fin n)}
    (e : Every Q Set.univ Δ b) (h : FitsArea Q L) (nz : b ≠ 0) (g : V) :
    ∃ J x y, Q g J 0 0 x y ∧ y ≠ 0 ∧
      ∀ i, i ∈ J ↔ i ∈ L g ∧ i ∈ Δ := by
  obtain ⟨J,K,u,v,r,q,rfl,rfl⟩ := e.split
    (Set.union_compl_self ({g} : Set V)).symm disjoint_compl_right
  obtain ⟨x,a⟩ := r.single rfl
  refine ⟨J,x,u,a,fun p => nz (by rw [p,zero_mul]),?_⟩
  intro i
  refine ⟨fun v => ⟨?_,mem_union_left _ v⟩,?_⟩
  · obtain ⟨j,t,w⟩ := h.localMask g _ _ _ a _ v
    exact Fin.ext w ▸ t
  rintro ⟨m,b⟩
  rcases mem_union.mp b with b|b
  · exact b
  obtain ⟨j,t,z⟩ := covers q h _ b
  exact False.elim (Set.disjoint_left.mp (h.apart j g t) z m)

theorem rates (r : Arrival n u d B D Γ U O k s H root)
    (a : ∀ g, Interval (orderTag n u.1.2) (Γ g).zone (m g) (t g))
    (z : ∀ g, Total (orderTag n u.1.2) (payline u 0) (m g) (t g) (Γ g).zone (U g) (O₀ g))
    (e : Every (offers B D Γ U O₀) Set.univ Δ b) (nz : b ≠ 0) :
    Global (orderTag n u.1.2) (payline u 0) Δ := by
  have f := fits r O₀
  refine basic a (fun g h t => by rw [r.zones,r.zones];exact B.apart _ _ t) ?_ ?_
  · intro i v
    obtain ⟨g,_,c⟩ := covers e f i v
    exact ⟨g,(r.zones g).symm ▸ c⟩
  intro τ β cut rev hit g
  obtain ⟨J,x,y,o,u,q⟩ := extract e f nz g
  unfold offers at o
  rw [physical_send] at o
  obtain ⟨x,y,⟨v,⟨X,a⟩⟩,rfl,rfl⟩ := o
  refine z g rev hit v ⟨X,a.nodup,?_,a.equation⟩ (fun d => u (by rw [d,map_zero]))
  intro i
  rw [a.labels,r.zones]
  simpa [footprint] using q i

end NR53.Wedge.Spin.Deferred.Thaw.Fast
