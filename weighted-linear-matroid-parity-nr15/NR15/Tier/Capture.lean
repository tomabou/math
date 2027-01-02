import NR15.Tier.WireBridge
import NR15.Tier.Observed
/-! Top response family in a prepared numerical frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Origin
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  {a b : ℤ} {x y : Ext F (Fin n → F)}

open NR15.Root NR15.Root.Tags NR15.Tier.Wire.Reader
variable {u W : Fin n → Fin n → F} {Y : Matrix (Fin n) (Fin n) F}
  {raw : Pillar R f → Selection p → Channel F (Fin n)}

def Captured (R : Hubs D H) (f : Fin n → Prop) (price : Fin n → ℤ)
    (fee : Fin p → ℤ) (owner : Fin p → Pillar R f)
    (raw : Pillar R f → Selection p → Channel F (Fin n)) (τ : Reprice.Task (Ordinary.Name p S) n)
    (a : Alt Y) (W : Fin n → Fin n → F) :=
  ∀ (k : Pillar R f) (K : Selection p), (∀ i ∈ K, owner i = k) →
    ∃ l, SourceWord τ (Sum.inl : Fin p → Ordinary.Name p S) K l ∧
      (∀ i, read (Tags.base R f k) (pushWord a W l) i ≠ 0 →
        level price (Tags.base R f k) i ≤ ∑ j ∈ K, fee j) ∧
      read (Tags.base R f k) (raw k K) =
        Tier.layer F (level price (Tags.base R f k)) (∑ j ∈ K,fee j)
          (read (Tags.base R f k) (pushWord a W l))

theorem physical_view (q : Branched.Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
    (h : Wire.Reader.Source (cabinet z) (Recording.label τ) C u) :
    View C (Recording.label τ) (fun i => z.2 i.val) (Wedge.home R) D.B u := by
  have y := h.model.view
  obtain ⟨a,b⟩ := Phys.printed (z:=start z 0) c.stack.root.data
  change currentPin n (cabinet z) = _ at a
  change entries n (cabinet z) = _ at b
  rw [a,b] at y
  exact ⟨y.fixed,fun j e => (y.trees j e).change
    (fun i _ => .inr (Bands.reverse_same (piles_same (x:=start z 0) q.filed.length i)))
    (fun _ _ => rfl),y.cross⟩

theorem saturated {l : List (Fin n)}
    (t : SourceWord τ (Sum.inl : Fin p → Ordinary.Name p S) K l) :
    Board.Saturated (Recording.label τ) {i | i ∈ l} := by
  intro i k e
  have m : τ.name i = τ.name k := by simpa [Recording.label] using congrArg τ.name e
  change i ∈ l ↔ k ∈ l
  rw [t.2,t.2,m]

theorem deploy [DecidableEq H] [Fintype (Pillar R f)]
    (q : Branched.Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
    (unique : NoNeutral A w L J S)
    (h : Wire.Reader.Source (cabinet z) (Recording.label τ) C u)
    (b : Computed (cabinet z) (Recording.label τ) C u Y W) :
    ∃ raw, Deployed q c raw ∧
      Captured R f (evalAt n z.1.1.2) (pairFee J w) (position q c) raw τ b.alt W := by
  obtain ⟨Q,t,d,y⟩ := physical (q.raw c) q.base.alt (physical_view q c h)
  have all (i : Pillar R f) (K : Selection p) (a : ∀ j ∈ K, position q c j = i) :
      ∃ y, Value Q i.val K y := by
    obtain ⟨w,x,b,y,v⟩ := t.all i.val i.property K fun _ e => congrArg Subtype.val (a _ e)
    exact ⟨y,w,b,x,v⟩
  obtain ⟨raw,v⟩ := canonical (c.stack.saved.shape paint_odd) d t.forgetful all t.account
  refine ⟨raw,⟨Tags.pure q c t v unique,evaluation q c t v.local_on,Q,t,d,v⟩,?_⟩
  intro i K r
  obtain ⟨l,o,x,e⟩ := y.observed (q.raw c) v t.account i K r
  have eq : pushWord b.alt W l = pushWord q.base.alt u l :=
    b.evaluation q.base.alt l (saturated o)
  exact ⟨l,o,by rw [eq]; exact x,by rw [eq]; exact e⟩

end NR15.Tier.Origin
