import NR15.Root.MdRibbon
import NR15.Root.MdCup
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Weave
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m t o i k : ℕ}
  {Q : FamilyOut F (Fin n)} {c : Upper (Fin n)}
  {π p s : Fin n → ℤ} {ρ : Fin n → Fin n} {χ : Fin n → Bool} {r : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {V : Grid F} {K H : Form F (Fin n → F)}
  {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {a b : Slip F (Fin n)} {X Y : List (Slip F (Fin n))} {L : Set (Fin n)}
  {lit : Mem Bool} 
open NR15.Root.Mid NR53.Branched.Refill NR53.Branched.Restitch
open NR53.Wedge.Spin.Crop NR53.Wedge.Spin.Deferred.Ledger.Masks
variable {e : Fin m ↪ Fin n} {x : Refill.File F} {z : Shelf F} {f : Fin n → Fin n}
  {d : Script}

/-- Priority follows the physical postorder pivot rule in either execution. -/
def Replayed (κ : Archive F (Fin n)) (L : Set (Fin n)) (π : Fin n → ℤ) : Prop :=
  ∀ {m} {e : Fin m ↪ Fin n} {x : Refill.File F},
    Slots e κ (Refill.tag x m) → L ⊆ Set.range e →
    (∀ i, e i ∈ L → x.table.2 i.val = π (e i)) → Priority x m

theorem of_played (w : Played κ L π) : Replayed κ L π :=
  fun y z f => w.transfer y z f

theorem rehearsed (w : Upper.Kept (WrittenAt (d.session n V)) r 0 c ρ π p s Q A₀)
    (num : d.count = c.nodes) (sz : d.width = n)
    (fees : ∀ i : Fin n, d.prices i.val = π i) :
    Replayed (d.tape n V) c.zone π := by
  intro m e x y u h
  have i : Script.Inked d V x e c.zone := by
    refine ⟨y.length,u,fun k a => Script.pass y u (shown_upper w.taped (Nat.zero_le _) ?_)⟩
    rw [zero_add,← num]
    exact a.trans_eq y.length
  exact i.priority sz (fun j a => (h _ a).trans (fees _).symm)

theorem mapped (v : Slots e κ (Refill.tag x m)) (u : Function.Surjective e)
    (a : ∀ i, rowBits m x.rows i = χ (e i))
    (t : (Refill.tag x m).Span 0 x.count Set.univ)
    (q : ∀ o < x.count, TraceRun.LinkAt x m o) : Adjacent κ χ := by
  intro o b c g h i w l z
  obtain ⟨j,j₀⟩ := u b.center
  obtain ⟨k,k₀⟩ := u c.center
  have y : o+1 < x.count := h.valid.trans_eq v.length.symm
  have g₁ (a) : a ∈ TraceRun.layer x m o ↔ e a ∈ b.domain :=
    (v.zone o g.valid a).trans (g.area _)
  have h₁ (a) : a ∈ TraceRun.layer x m (o+1) ↔ e a ∈ c.domain :=
    (v.zone (o+1) h.valid a).trans (h.area _)
  have r : Packing.IndexStack.wide j (TraceRun.layer x m o) := by
    obtain ⟨p,s,f,d,α,β,γ⟩ := w
    obtain ⟨i,rfl⟩ := u p
    obtain ⟨a,rfl⟩ := u s
    exact ⟨i,a,(g₁ i).mpr f,(g₁ a).mpr d,fun e => α (e ▸ j₀),
      fun e => β (e ▸ j₀),fun e => γ (congrArg _ e)⟩
  have d := q _ y _ rfl (TraceRun.layer x m (o+1)) j k
    ⟨y,t,fun _ => Iff.rfl,v.pin _ g.valid j (by rw [j₀,g.pin]),
      (g₁ _).mpr (j₀.symm ▸ i),r,fun a y => (h₁ _).mpr (l ((g₁ _).mp y)),
      fun i y p => (g₁ _).mpr (z _ ((h₁ _).mp y) ((a _).symm.trans p))⟩
    (v.pin _ h.valid k (by rw [k₀,h.pin]))
  rw [← j₀,← k₀]
  exact d.imp (congrArg _) (fun h => by rwa [← a,← a])

def complete (z : Shelf F) : Branched.Shrink F :=
  (Restart.sort (fun _ => true) z.board.2.1 z.width,z.1)

def labels (z : Shelf F) : Mem ℕ :=
  tab 0 (complete z).width (fun i => (complete z).pos (z.owner ((complete z).label i)))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem realized (g : Shelf.Ok z c f ρ π p χ Q A₀ K)
    (partners : Partners c.zone) (w : Replayed (orderTag n z.old) c.zone π) :
    Adjacent (orderTag n z.old) χ := by
  have h := g.width
  subst n
  obtain ⟨e,v,u⟩ := Restart.sorted (fun _ => true) z.board.2.1 z.width
  have e₁ : (fun i : Fin z.width => z.board.2.1 i.val) = χ := funext g.values.color
  rw [e₁] at v
  have u : Function.Surjective e := fun i => (u i).mpr rfl
  let y := complete z
  let t := file y (labels z)
  have v : Assign y.1 e χ := v
  have f₁ : Slots e (orderTag z.width z.old) (Refill.tag t y.width) := v.slots
  have room : c.zone ⊆ Set.range e := fun i _ => u i
  have price : leafFees z.width y.2.1 = π := funext g.fees
  have pr : Priority t y.width :=
    w f₁ room (fun i _ => (congrFun v.fees i).trans (g.fees _))
  choose φ a using (fun i => u (f (e i)))
  have r : ∀ i, e i ∈ c.hidden → e (φ i) = ρ (e i) :=
    fun i m => (a i).trans (same_hidden g.labels m)
  have key (i : Fin y.width) : t.root i.val = (φ i).val := by
    change labels z i.val = _
    rw [labels,tab_in _ _ i.isLt]
    change y.pos (z.owner (y.label i.val)) = _
    erw [v.addr,g.names,← a]
    exact v.pos _
  have t₀ := g.tape
  have v₀ := g.leaves
  rw [← price] at t₀ v₀
  obtain ⟨d,Q,G,h₀,r₀,_,_⟩ := v.upperBuild g.values room t₀ g.length g.openAt rfl r
  have a₀ := g.labels.restrict h₀ a r
  have b := h₀.fits v₀ room
  have h₁ : signs χ ∘ e = tones y.width y.rows := by
    change signs (χ ∘ e) = _
    rw [v.rows_first];rfl
  erw [h₁,← v.fees] at b
  have pp : Partners d.zone := by
    intro i h
    obtain ⟨k,l,v⟩ := partners _ (mt h₀.full.mem.mpr h)
    obtain ⟨j,rfl⟩ := u k
    exact ⟨j,mt h₀.full.mem.mp l,fun h => v (congrArg e h)⟩
  have num : t.count = d.nodes := g.length.trans h₀.nodes.symm
  have m := r₀.kept.taped.span
  rw [zero_add,← num] at m
  refine mapped f₁ u (fun i => congrFun v.rows_first.symm i)
    ⟨fun _ _ _ _ _ => Set.mem_univ _,m.active,m.nested⟩ ?_
  intro i l
  exact TraceRun.upper_links (x:=t) r₀ key a₀ b (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro j h; omega) (r₀.kept.taped.built.surface (h₀.full.blank g.openAt))
    pr pp (Nat.zero_le _) (by rwa [zero_add,← num])

theorem compression (g : Shelf.Ok z c f ρ π p χ Q A₀ K)
    (partners : Partners c.zone) (w : Replayed (orderTag n z.old) c.zone π)
    (y : Wide n z.old) (a : Ripe c) :
    Bands.Compact n z.board.2.1 z.old := by
  have h : χ = colors n z.board.2.1 := (funext g.values.color).symm
  subst χ
  exact compact (realized g partners w) y g.tape g.length a g.leaves

end NR15.Root.Weave
