import NR15.Root.MdSoundRelease
import NR15.Root.MdSoundStack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}

local notation "tone" => palette n f
local notation "grade" => agreement n₀ f j

variable {gate₀ gate : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}
set_option maxHeartbeats 2400000 in
theorem Scene.unlockSound
    (s : Scene A w L J a c ρ π τ (palette n f) Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend (.refl _) c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (path : Lineage B D) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (v : Detailed n₀ x₁ f j (Function.Embedding.refl _) B B.axis (skeleton Γ) base κ ω Δ
        c D ρ π (forestForm M A₀) u σ π₀ U l₀ Z₀ H₀ c₀ c₁ x' y')
    (entry : ∀ g, LoggedEcho B θ π₀ Γ U O (orderTag n ω) base H₀ g Δ)
    (link : Guards Γ gate₀ gate Λ Δ Ξ) (broad : NR15.Root.Weave.Strong c)
    (bx : Upper.Kept (NR15.Tier.Track.Resonant gate₀ Λ (orderTag n κ).Known) true 0 c ρ π τ (palette n f) Q A₀)
    (flat : ∀ i j, c.full.together i j → M.val (axis F i) (axis F j) = 0)
    (tim : ∀ l d, c.Site l d → ∀ g, B.axis g ∈ d.zone → restoredTime n₀ B.axis g = l)
    (ev : Every (offers B D Γ U O) Set.univ Δ y)
    (nz : vac ((forestForm M A₀).C y) ≠ 0) :
    let r₃ := sessionAt n₀ n c₀ c₁ x' y'
    let r₄ := agreement n₀ f j
    ∃ z d φ Y p₂ Q₂ C N H K E' η' δ',
      Upper.Align.Motion c z ∧ Fills Γ z d univ ∧
      n₀.script.count = d.nodes ∧ n₀.script.width = n ∧
      Correct n₀.script.1 ∧
      n₀.script.Match n (simulate n₀.script.1 n₀.choices c₀ c₁ x' y')
        (invoke n₀.script.1 n₀.choices c₀ c₁) ∧
      n₀.script.Regular (twist Y (blend (.refl _) c B.side (palette n f))) r₄ ∧
      (∀ i : Fin n, n₀.script.prices i.val = twist Y (blend (.refl _) c π₀ π) i) ∧
      Restored d θ φ c.hidden (blend (.refl _) c π₀ π) (blend (.refl _) c B.side (palette n f))
        τ (∑ g, Ledger.amounts B D g) (∑ g, Ledger.weights B D g) M
        ((Ledger.chain B U D l₀).trans A₀) Y p₂ K ∧
      (∀ i, i ∈ Y ↔ i ∈ Δ) ∧
      Upper.Display true d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side (palette n f))) Q₂ C N ∧
      Upper.Residue d (twist Y (blend (.refl _) c π₀ π))
        (twist Y (blend (.refl _) c B.side (palette n f))) H ∧
      K = H.plus (forestForm N C) ∧
      Upper.Kept (NR15.Tier.Track.Resonant (fun L => gate L ∧ Disjoint L d.hidden) Ξ
          (WrittenAt r₃)) true 0 d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side (palette n f))) Q₂ C ∧
      r₃.Shows d.nodes C ∧ r₃.Balanced 0 d.nodes d.zone p₂ ∧
      Marks r₃ r₄ 0 d.nodes d.zone (twist Y (blend (.refl _) c B.side (palette n f))) ∧
      History (mates a) k d φ (twist Y (blend (.refl _) c π₀ π))
        (twist Y (blend (.refl _) c B.side (palette n f))) E' η' δ' ∧
      Scene A w L (J ∆ project a d Y) a d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side (palette n f))) Q₂ C N E' η' ∧
      account w L (J ∆ project a d Y) S δ' = account w L J S (δ + ∑ g, Ledger.amounts B D g) ∧
      ∀ T, Possible Q τ M (a.removed T) ↔ Possible Q₂ p₂ N (a.removed T) := by

  dsimp only
  have sync := v.maps.sync
  have b := bx.applyCheck (b:=(orderTag n κ).Known) (fun _ _ _ _ _ _ _ _ _ v => v.1)
  have z₀ := data.storage path
  obtain ⟨z,d,mov,m,sz⟩ := z₀.column sync b v.maps.length v.maps.files.first tim
  have w : l₀.toFinset = univ := by ext g; simp [v.all.all g]
  have inner := b.clean.build.surface flat
  have vis := mov.keeps F bx
  have io : FitsInside z.full A₀ (Spin.physical (forestForm M A₀)) :=
    fun i j h => inner i j ((mov.props.2.2.2.1 i j).mpr h)
  have lo := v.lowEcho data path entry b inner
  have hi := v.top_answers data path
  have comp := z₀.finishSound (sync.moved mov) vis io s.odd v.all.nodup w hi lo link (broad.move mov) m
  have start : (sessionAt n₀ n c₀ c₁ x' y').Start Δ 0 d.zone (blend (.refl _) z π₀ π) := by
    rw [blended mov]
    exact v.start
  have s₀ := s.moved b mov
  rw [← blended (η:=η) mov] at s₀
  have issued := s₀.issuedSound data pairs (sync.moved mov) src past m.filled comp ev nz start
  rw [blended mov,blended mov,← mov.props.2.1] at issued
  obtain ⟨φ,Y,p₂,Q₂,C,N,H,K,E',η',δ',res,labels,tail⟩ := issued
  have count : n₀.script.count = d.nodes := by
    rw [← sz,← v.maps.length]
    change n₀.raw.count = _
    rw [v.maps.total,v.maps.files.total,← v.maps.files.mass,v.maps.files.record.place_eq]
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,mov,m.filled,count,v.maps.width.symm,
    v.maps.inside.sorted.checked,v.matched,v.regular ?_ labels,?_,res,labels,tail⟩
  · exact fun i h w => h (res.hidden _ ((labels i).mpr w))
  intro i
  change (n₀.script.session n x').charge 0 i = _
  rw [v.start (Λ:=Set.univ) i (Set.mem_univ _)]
  simp only [twist,labels,Finset.mem_coe]
end NR53.Wedge.Spin.Deferred.Nested
