import NR15.Cedar.Specific
import NR15.Laurel.Stationary
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
set_option maxHeartbeats 1800000 in
theorem dist_reset (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) :
    let d := sent (sheet r p z v l u x)
    ∀ [NeZero (refresh d).1.width], Distinct (refresh d).1.width (refresh d).1.tape := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (Branched.start z 0) x.2 := a₀.split
  dsimp only
  rw [sent_eq,h.filed.length]
  rw [h.filed.length] at t
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Branched.Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (Restart.normalized z x) := by
    rw [Restart.normalized,h.filed.length]
    exact a.peeled g tw
  obtain ⟨β,r₀⟩ := b.2.1
  obtain ⟨q',r',_⟩ := r₀.change b.1 c₀ e₀
  obtain ⟨unit,t₀,gray⟩ := colors k h.filed a₀.sparse m
  let y := transition (revision n r p v l u (Restart.normalized z x).1,(Restart.normalized z x).2)
  have loc := locates (y:=y) h.filed b.1.names c₀ e₀.sub
  have lit (j : ↥S) : y.1.1.2.1 (((layout τ).restrict e₀.sub).unit j).val = true :=
    (Restart.stable b.1 c₀ e₀ (not_unit _ _ e₀.sub j)).trans (unit _)
  have gray' (j : ↥S) : y.1.1.2.1 (injectName τ e₀.sub (.inr j,true)).val = t₀ :=
    (Restart.stable b.1 c₀ e₀ (not_gate τ _ _ ⟨j.val,e₀.sub j.property⟩)).trans (gray _)
  obtain ⟨m',ν,e',w',_⟩ := loc.place lit ⟨t₀,gray'⟩ w J
  intro hdim
  refine dist_station (R:=request r p z v u y) w' r'.1 ?_
  intro hn
  have p₀ := (original_color a₀ b₀).1
  rw [h.filed.length] at p₀
  have ec := Forest.economy_of_trace (lit:=x.1.2.1) p₀ b.2.2.2.1
  exact NR15.Laurel.stationary r₀ b.1 c₀ e₀ ec


end NR15.Cedar
