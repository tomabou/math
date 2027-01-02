import NR15.Tier.ZeEcho
import NR15.Tier.ZgEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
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
variable {r₃ : Session F (Fin n)} {r₄ : ℕ → ℤ} {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}

theorem Scene.issuedEcho
    (s : Scene A w L J a c ρ π τ χ Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend (.refl _) c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (v : Synced (.refl _) B D c ρ π χ) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (a' : Fills Γ c d univ)
    (z : Reserved (Below Γ) r₃ r₄ Δ 0 Eq P Set.univ d θ c.hidden
        (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) τ χ (∑ g, Ledger.amounts B D g)
        (∑ g, Ledger.weights B D g) Q A₀ ((Ledger.chain B U D l₀).trans A₀))
    (ev : Every P Set.univ Δ y)
    (nz : vac ((forestForm M A₀).C y) ≠ 0)
    (start : r₃.Start Δ 0 d.zone (blend (.refl _) c π₀ π)) :
    ∃ φ Y p₂ Q₂ C N H K E' η' δ',
      Restored d θ φ c.hidden (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ)
        τ (∑ g, Ledger.amounts B D g) (∑ g, Ledger.weights B D g) M
        ((Ledger.chain B U D l₀).trans A₀) Y p₂ K ∧
      (∀ i, i ∈ Y ↔ i ∈ Δ) ∧
      Upper.Display true d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C N ∧
      Upper.Residue d (twist Y (blend (.refl _) c π₀ π))
        (twist Y (blend (.refl _) c B.side χ)) H ∧
      K = H.plus (forestForm N C) ∧
      Upper.Kept (NR15.Tier.Track.Resonant (fun L => Below Γ L ∧ Disjoint L d.hidden) Δ
          (WrittenAt r₃)) true 0 d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C ∧
      r₃.Shows d.nodes C ∧ r₃.Balanced 0 d.nodes d.zone p₂ ∧
      Marks r₃ r₄ 0 d.nodes d.zone (twist Y (blend (.refl _) c B.side χ)) ∧
      History (mates a) k d φ (twist Y (blend (.refl _) c π₀ π))
        (twist Y (blend (.refl _) c B.side χ)) E' η' δ' ∧
      Scene A w L (J ∆ project a d Y) a d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C N E' η' ∧
      account w L (J ∆ project a d Y) S δ' = account w L J S (δ + ∑ g, Ledger.amounts B D g) ∧
      ∀ T, Possible Q τ M (a.removed T) ↔ Possible Q₂ p₂ N (a.removed T) := by
  have o := blend_odd data.odd s.odd (.refl _) c
  have u := a'.oriented s.build.separate s.uniform data.hue (v.hinged s.build data.odd s.odd π₀)
  have out (i : Fin n) (m : i ∉ d.zone) : i ∉ c.hidden :=
    fun t => m (a'.zone ▸ c.hidden_subset t)
  have sp := a'.extend s.space pairs
  have sel : footprint Eq Δ = (Δ : Set (Fin n)) := by ext i; simp [footprint]
  obtain ⟨x,φ,Y,p₂,s₂,Q',A₁,G₀,G₁,X,K,m,r,ds,⟨Q₂,C,N,H,b,k',q,w₀,w₁,w₂,_,ref⟩,marks⟩ :=
    z.issue o (fun i n => blend_ordinary (out i n)) u s.legal ev nz sel start
  have e := m.equal_output r s.legal ref b.legal q
  obtain ⟨E',η',δ',x',y',a₀⟩ := s.released (past.expose src a') sp a'.zone.symm o u
    (fun i m => blend_ordinary (out i m)) r b k' q
  exact ⟨φ,Y,p₂,Q₂,C,N,H,K,E',η',δ',r,ds,b,k',q,w₀,w₁,w₂,marks,x',y',a₀,
    fun T => e _ (fun i m => sp.out T i (mem_toList.mpr m))⟩

end NR53.Wedge.Spin.Deferred.Nested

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

set_option maxHeartbeats 1800000 in
theorem Scene.unlockEcho
    (s : Scene A w L J a c ρ π τ (palette n f) Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend (.refl _) c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (path : Lineage B D) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (v : Detailed n₀ x₁ f j (Function.Embedding.refl _) B B.axis (skeleton Γ) base κ ω Δ
        c D ρ π (forestForm M A₀) u σ π₀ U l₀ Z₀ H₀ c₀ c₁ x' y')
    (entry : ∀ g, LoggedEcho B θ π₀ Γ U O (orderTag n ω) base H₀ g Δ)
    (b : Upper.Kept (orderTag n κ).Known true 0 c ρ π τ (palette n f) Q A₀)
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
      Upper.Kept (NR15.Tier.Track.Resonant (fun L => Below Γ L ∧ Disjoint L d.hidden) Δ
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
  have z₀ := data.storage path
  obtain ⟨z,d,mov,m,sz⟩ := z₀.column sync b v.maps.length v.maps.files.first tim
  have w : l₀.toFinset = univ := by ext g; simp [v.all.all g]
  have inner := b.clean.build.surface flat
  have vis := mov.keeps F b
  have io : FitsInside z.full A₀ (Spin.physical (forestForm M A₀)) :=
    fun i j h => inner i j ((mov.props.2.2.2.1 i j).mpr h)
  have lo := v.lowEcho data path entry b inner
  have hi := v.top_answers data path
  have comp := z₀.finishEcho (sync.moved mov) vis io s.odd v.all.nodup w hi lo m
  have start : (sessionAt n₀ n c₀ c₁ x' y').Start Δ 0 d.zone (blend (.refl _) z π₀ π) := by
    rw [blended mov]
    exact v.start
  have s₀ := s.moved b mov
  rw [← blended (η:=η) mov] at s₀
  have issued := s₀.issuedEcho data pairs (sync.moved mov) src past m.filled comp ev nz start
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


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "tone" => palette n b.lit
local notation "fee" => blend emb c π₀ π
local notation "hue" => blend emb c B.side (palette n b.lit)

open NR15.Root.Weave
variable [NeZero n]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem Scene.extractedEcho
    (s : Scene A w L J a c ρ π τ tone Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend emb c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (path : Lineage B D) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (v : Detailed b.notice b.orders b.lit b.cold emb B B.axis (skeleton Γ)
      base b.upper b.tape Δ c D ρ π (forestForm M A₀) u σ π₀ U l₀ Δ.toList H₀
      (b.main M₁ N₁ (cash b.desk board b.mask) rol) (b.ordinary M₁ N₁ old) x' y')
    (pinned : ∀ g, (b.tape.2.1.2 (base g+(Γ g).nodes)).1 = (B.axis g).val)
    (entry : ∀ g, LoggedEcho B θ π₀ Γ U O (orderTag n b.tape) base H₀ g Δ)
    (vis : Upper.Kept (orderTag n b.upper).Known true 0 c ρ π τ tone Q A₀)
    (flat : ∀ i j, c.full.together i j → M.val (axis F i) (axis F j) = 0)
    (tim : ∀ l d, c.Site l d → ∀ g, B.axis g ∈ d.zone → restoredTime b.notice B.axis g = l)
    (ev : Every (offers B D Γ U O) Set.univ Δ y)
    (nz : vac ((forestForm M A₀).C y) ≠ 0)
    (areas : ∀ g, Spine (Γ g) r₁ θ π₀ B.side)
    (broad : Strong c) (inside : ∀ g, Strong (Γ g))
    (actual : Spine c r₂ ρ π tone)
    (names : ∀ i ∉ c.hidden, r₁ i = r₂ i)
    (maps : ∀ i ∈ c.hidden, r₁ i ∈ c.hidden)
    (scope : ∀ i ∉ c.zone, r₁ i = i)
    (pair : Refill.Partners c.zone)
    (color : Branched.signs σ = tone)
    (f : Flip.Encodes board
      (Spin.physical (contactForm B.sockets B U D l₀ (Pad emb (forestForm M A₀))))
      (inputColor b.desk.screen B D))
    (fixed : ∀ i, r₁ (r₁ i) = r₁ i)
    (wid : i₀.1 = n) (names₀ : ∀ i : Fin n, i₀.2.1 i.val = (r₁ i).val)
    (mask₀ : ∀ i : Fin n, i₀.2.2.1 i.val = true ↔ i ∈ a₁.hidden)
    (sel : i₀.2.2.2 = b.mask) :
    let out := imprint b M₁ N₁ old board rol i₀
    let y₁ := keys b M₁ N₁ old board rol
    ∃ d φ Y p₂ Q₂ C N H E' η' δ' r' s',
      Covers Γ d ∧ Strong d ∧
      (∃ z, Upper.Align.Motion c z ∧ Fills Γ z d univ) ∧
      NR15.Root.Weave.Rated n out.old d.zone (twist Y fee) ∧
      Phys.Bands.Compact n out.board.2.1 out.old ∧
      (∀ i, i ∈ Y ↔ i ∈ Δ) ∧
      d.Changed θ φ Y ∧
      signs s' = twist Y hue ∧
      History (mates a) k d φ (twist Y fee) (signs s') E' η' δ' ∧
      Scene A w L (J ∆ project a d Y) a d φ (twist Y fee) p₂
        (signs s') Q₂ C N E' η' ∧
      account w L (J ∆ project a d Y) S δ' = account w L J S (δ + ∑ g, Ledger.amounts B D g) ∧
      (∀ T, Possible Q τ M (a.removed T) ↔ Possible Q₂ p₂ N (a.removed T)) ∧
      Shelf.Ok out d r' φ (twist Y fee) p₂ s' Q₂ C N ∧
      (∀ i, r₁ (r' i) = r₁ i) ∧ (∀ i ∉ d.hidden, r' i = r₁ i) ∧
      Flip.Encodes (corrections b board i₀) (Spin.physical H) s' ∧
      Contacts.Remap.Runs.Blocks b.notice.script.count (fun o => (out.old.2.1.2 o).1)
        b.notice.script.cuts ∧
      Pages.Compressed.Tracks out.old b.notice.script.cuts (b.notice.script.addresses y₁) ∧
      (∃ K, Restored d θ φ c.hidden fee hue τ (∑ g, Ledger.amounts B D g)
        (∑ g, Ledger.weights B D g) M ((Ledger.chain B U D l₀).trans A₀) Y p₂ K ∧
        Upper.Display true d φ (twist Y fee) p₂ (twist Y hue) Q₂ C N ∧
        Upper.Residue d (twist Y fee) (twist Y hue) H ∧ K=H.plus (forestForm N C)) ∧
      Colors b.notice b.orders b.lit b.cold B D base Γ b.upper b.tape out.old Δ s'
        c ρ π π₀ (forestForm M A₀) u σ ∧
      out.old.1 = b.notice.script.count ∧
      Upper.Kept (NR15.Tier.Track.Resonant (fun L => Below Γ L ∧ Disjoint L d.hidden)
          Δ (orderTag n out.old).Known) true 0 d φ (twist Y fee) p₂ (signs s') Q₂ C ∧
      ∃ x₀, out.old = b.notice.script.refreshed n x₀ := by
  dsimp only
  obtain ⟨z,d,φ,Y,p₂,Q₂,C,N,H,K,E',η',δ',mov,m,count,width,good,match₀,reg,fees,res,labels,
    view,r,eq,tapeEcho,_,_,marks,hist,s₁,cost,test⟩ :=
    s.unlockEcho data pairs path src past v entry vis flat tim ev nz
  have tape := tapeEcho.applyCheck (b:=WrittenAt _) (fun _ _ _ _ _ _ _ _ _ h => h.1)
  have sp := Fills.resume_move mov m areas actual (mov.keeps F vis).clean.build.separate names maps
  have inp : Refill.Repoint.InputOK i₀ r₁ d Y :=
    ⟨wid,fixed,names₀,fun i => by rw [← src.hidden m.covers]; exact mask₀ i,
      fun i => by rw [sel]; exact (v.asked i).trans (labels i).symm⟩
  have flip := data.collect path v.all s.build v.maps.sync v.close color
    (mask:=b.mask) (fun i => (v.asked i).trans (labels i).symm) f res
  have zone := mov.props.1.trans m.zone
  rw [zone] at scope pair
  let s' := finalColor b.desk.screen B D l₀ emb Y
  have sign : signs s' = twist Y hue := flip.signs
  obtain ⟨r',ok,uz,vz,az,rate,play,b₀,c₀,eg⟩ :=
    NR15.Root.Mid.recertify_paint sp scope inp res.pairs pair s₁.uniform sign view r eq flip.board
      tape count width fees good marks reg match₀
  have root : Strong d := (broad.move mov).fill m (fun g _ => inside g)
  have comp := compression ok pair play (root.full ok.tape ok.length) root.ripe
  rw [← sign] at hist s₁
  let x := simulate b.notice.script.1 b.notice.choices
    (b.main M₁ N₁ (cash b.desk board b.mask) rol) (b.ordinary M₁ N₁ old) x' y'
  have tapeEq : (imprint b M₁ N₁ old board rol i₀).old =
      b.notice.script.refreshed n x := eg
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m.covers,root,⟨z,mov,m⟩,rate,comp,labels,res.pairs,sign,hist,s₁,cost,test,ok,uz,vz,az,b₀,c₀,
    ⟨K,res,view,r,eq⟩,?_,congrArg Prod.fst eg,?_,_,eg⟩
  swap
  · rw [tapeEq,sign]
    exact tapeEcho.applyCheck (fun _ _ _ _ _ _ _ _ _ h => ⟨Script.written h.1,h.2⟩)
  rw [tapeEq]
  refine ⟨v.toInputRules,rfl,?_,?_,v.prepared,v.earlier,?_,?_,?_,data.shares path ev ?_⟩
  · intro o ho
    have he := Script.flags (s:=b.notice.script) (n:=n) (x:=x) ho
    change ((b.notice.script.refreshed n x).2.1.2 o) = _ at he
    ext i
    change ((b.notice.script.refreshed n x).2.1.2 o).2.2.2.2 i.val = true ↔
      b.notice.raw.bit o i.val = true
    rw [he]
    exact iff_of_eq (congrArg (· = true) (v.maps.inside.read ho (v.maps.width ▸ i.isLt)))
  · intro o ho
    obtain ⟨i,_,grade,signal⟩ := marks o (Nat.zero_le _) (count ▸ ho)
    refine ⟨i,?_,by rw [sign]; exact grade⟩
    have he := Script.flags (s:=b.notice.script) (n:=n) (x:=x) ho
    change ((b.notice.script.refreshed n x).2.1.2 o) = _ at he
    rw [he]
    exact signal.selected
  · simpa only [skeleton,shadow_nodes] using pinned
  · rw [sign]
    funext i
    simp only [onSide,twist,labels,mem_coe]
  · exact fun i h => res.hidden i ((labels i).mpr h)
  · intro h
    apply nz
    rw [h,map_zero,map_zero]

end NR53.Wedge.Spin.Deferred.Nested

