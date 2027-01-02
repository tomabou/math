import NR15.Root.MdLoose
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

/-- Numerical output combining active and settled packets. The two
bulk tables are accompanied by the physical circuit sheet and pin names. -/
def imprint (b : Folio F) (M₁ N₁ : Mem (Front.Pile F)) (old board : Flip.Board F)
    (rol : ℕ → Grid F → Grid F) (i₀ : Refill.Repoint.Input) : Shelf F :=
  let o := cash b.desk board b.mask
  let z := b.vectors M₁ N₁ old o rol
  renewed i₀ o.2.2 b.notice.script (b.notice.script.unpack z)

def corrections (b : Folio F) (board : Flip.Board F) (i₀ : Refill.Repoint.Input) :=
  prune i₀ (cash b.desk board b.mask).2.2 true

def keys (b : Folio F) (M₁ N₁ : Mem (Front.Pile F)) (old board : Flip.Board F)
    (rol : ℕ → Grid F → Grid F) := b.vectors M₁ N₁ old (cash b.desk board b.mask) rol

theorem tight_calls
    (v : InputRules b.notice b.orders b.lit b.cold emb B B.axis (skeleton Γ)
      base b.upper b.tape Δ c D ρ π (forestForm M A₀) u σ π₀)
    (w : b.width = n)
    (c₁ : Pack.Checked n b.upper) (c₂ : Pack.Checked n b.tape)
    (y : Uses n b.upper M₁)
    (z : Uses n b.tape N₁)
    (f : Flip.Encodes board
      (Spin.physical (contactForm B.sockets B U D l₀ (Pad emb (forestForm M A₀))))
      (inputColor b.desk.screen B D))
    (p₀ : Flip.Encodes old (Spin.physical H₀) s₀)
    (r₂ : Rolled rol emb B U D l₀) (l : CutList l₀) :
    ∃ x y, Detailed b.notice b.orders b.lit b.cold emb B B.axis (skeleton Γ)
      base b.upper b.tape Δ c D ρ π (forestForm M A₀) u σ π₀ U l₀ Δ.toList H₀
      (b.main M₁ N₁ (cash b.desk board b.mask) rol) (b.ordinary M₁ N₁ old) x y := by
  have a : ∀ i, i ∈ Δ.toList ↔ i ∈ (Δ : Set (Fin n)) := fun i => Finset.mem_toList
  exact Folio.raw_certificate (o₂:=cash b.desk board b.mask) v w c₁ c₂ y z f
    (v.close.mask_at (mask:=b.mask) (fun i => (v.asked i).trans (a i).symm) l)
    p₀ rfl r₂ l a

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem Scene.recovered
    (s : Scene A w L J a c ρ π τ tone Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend emb c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (path : Lineage B D) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (v : Detailed b.notice b.orders b.lit b.cold emb B B.axis (skeleton Γ)
      base b.upper b.tape Δ c D ρ π (forestForm M A₀) u σ π₀ U l₀ Δ.toList H₀
      (b.main M₁ N₁ (cash b.desk board b.mask) rol) (b.ordinary M₁ N₁ old) x' y')
    (entry : Logged B θ π₀ Γ U O (orderTag n b.tape) base H₀)
    (vis : Upper.Kept (orderTag n b.upper).Known true 0 c ρ π τ tone Q A₀)
    (flat : ∀ i j, c.full.together i j → M.val (axis F i) (axis F j) = 0)
    (tim : ∀ l d, c.Site l d → ∀ g, B.axis g ∈ d.zone → restoredTime b.notice B.axis g = l)
    (ev : Every (offers B D Γ U O) Set.univ Δ y)
    (nz : vac ((forestForm M A₀).C y) ≠ 0)
    (areas : ∀ g, Spine (Γ g) r₁ θ π₀ B.side)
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
      Covers Γ d ∧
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
      Pages.Compressed.Tracks out.old b.notice.script.cuts (b.notice.script.addresses y₁) := by
  dsimp only
  obtain ⟨z,d,φ,Y,p₂,Q₂,C,N,H,K,E',η',δ',mov,m,count,width,good,match₀,reg,fees,res,labels,
    view,r,eq,tape,_,_,marks,hist,s₁,cost,test⟩ :=
    s.unlock data pairs path src past v entry vis flat tim ev nz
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
  obtain ⟨r',ok,u,v,a,b₀,c₀⟩ :=
    NR15.Root.Mid.issued sp scope inp res.pairs pair s₁.uniform sign view r eq flip.board
      tape count width fees good marks reg match₀
  rw [← sign] at hist s₁
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m.covers,labels,res.pairs,sign,hist,s₁,cost,test,ok,u,v,a,b₀,c₀⟩

end NR53.Wedge.Spin.Deferred.Nested
