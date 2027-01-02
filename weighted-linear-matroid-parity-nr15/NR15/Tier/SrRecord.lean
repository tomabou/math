import NR15.Tier.SrOpen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem Started.depth
    (b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z) :
    ∀ i, TrueDepth (piles n (conclude z) i) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,q,_,_⟩ := b.ready
  have r : History τ (Uncut.change (adjusted pivot delay K arm) W) (Front.paint n z.1.1) z univ := by
    refine ⟨?_,b.init.depth,rfl,fun i _ => b.init.toll i⟩
    rw [(Phys.printed a.ready.root.data).1,(Phys.printed a.ready.root.data).2]
    exact ⟨_,q.chart⟩
  exact (r.advance (Front.walk a.ready)).depth

theorem Started.exit
    (b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z)
    (h : Joined pivot price delay times color arm K)
    (v : Seen s z k (adjusted pivot delay K arm) G (center pivot arm) probe) :
    ∃ G' N s' l,
      Exit pivot price delay K arm color z (conclude z) (Uncut.change (adjusted pivot delay K arm) W)
        (Recording.label τ) W N G' ∧
      Seen s' (conclude z) k (adjusted pivot delay K arm) G' (center pivot arm) probe ∧
      Trace s s' l := by
  obtain ⟨_,_,_,_,_,_,_,_,a,q,u,v'⟩ := b.ready
  exact arrive a h (Front.walk a.ready) q u v' v

set_option maxHeartbeats 1000000 in
theorem finish (e : ChildrenAt τ q a κ β K G M W π p price color)
    (b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z)
    (h : Formation q pivot price delay times color arm K) (w : Joining q r₀ pivot K arm)
    (j : Exit pivot price delay K arm color z (conclude z) A (Recording.label τ) W N L) :
    let y := thin (conclude z)
    ∃ γ, ChildrenAt τ r₀ a (record y) γ (afterTable pivot K arm) (exiting L pivot arm) N
      (chainMap pivot arm W) (leafPrice n y) (evalAt n y.1.1.1.2)
      (outerPrices pivot price delay budget) color := by
  let y := thin (conclude z)
  have r := b.init.completed h.joined
  obtain ⟨γ,v⟩ := j.restored h.joined (Reader.binary τ) b.depth (by change Twins (Recording.label τ) (Front.paint n y.1.1);unfold y;rw [r.same]; exact b.init.signs)
  have g := v.contained (b.init.grouped h.joined b.stable) b.roots
  have eq : Front.paint n y.1.1 = tones n a := r.same.trans b.shade
  have m := v.map_local g
  have t := j.link.recover m.1 m.2 (e.previous_local w)
  refine ⟨γ,e.rows,r.toll,?_,g,t,j.unit,?_,?_,j.link,Uncut.change K W,?_⟩
  · exact e.signs
  · rw [← b.limit];exact j.carries
  · rw [← shade_of_paint eq];exact j.sides
  rw [block_id (internal_transport t w.after),afterTable,← h.joined.restore_full L,repaired_exact]
  rw [← eq]
  exact v

end NR15.Small.Screen

