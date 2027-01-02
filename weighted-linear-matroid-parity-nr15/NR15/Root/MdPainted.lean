import NR15.Root.MdShades
import NR15.Root.MdThawed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h t m j d D i l k : ℕ} {T : ι → ℝ} {M : Mem (Pile F)}
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Branched.Refill NR53.Branched.Restitch NR53.Postorder.Split
variable {z : Shelf F} {q : Fin n → ℤ} {t₀ : Script} {x₀ y₀ : Grid F}
  {b₀ : Flip.Board F} {i₀ : Refill.Repoint.Input} {H : Form F (Fin n → F)} {grades : ℕ → ℤ}

/- The thaw writes two boards, the shared price vector and the new pin directory. -/

open NR15.Root.Weave
variable [NeZero n]

theorem recertify_paint
    (sp : Spine c r ρ π χ)
    (scope : ∀ i ∉ c.zone, r i = i)
    (inp : Refill.Repoint.InputOK i₀ r c Z)
    (ch : c.Changed ρ φ Z)
    (pair : Partners c.zone)
    (u : c.uniform (twist Z χ))
    (color : signs s = twist Z χ)
    (view : Upper.Display true c φ (twist Z π) q (twist Z χ) Q A₀ A)
    (res : Upper.Residue c (twist Z π) (twist Z χ) H)
    (eq : K = H.plus (forestForm A A₀)) (form : Flip.Encodes b₀ (Spin.physical K) s)
    (b : Upper.Kept (WrittenAt (t₀.session n x₀)) true 0 c φ (twist Z π) q (twist Z χ) Q A₀)
    (count : t₀.count = c.nodes) (width : t₀.width = n)
    (fees : ∀ i : Fin n, t₀.prices i.val = twist Z π i)
    (good : Correct t₀.1)
    (m : Marks (t₀.session n x₀) grades 0 c.nodes c.zone (twist Z χ))
    (reg : t₀.Regular (twist Z χ) grades)
    (match₀ : t₀.Match n x₀ y₀) :
    ∃ r', Shelf.Ok (renewed i₀ b₀ t₀ (t₀.unpack y₀)) c r' φ (twist Z π) q s Q A₀ A ∧
      (∀ i, r (r' i) = r i) ∧ (∀ i ∉ c.hidden, r' i = r i) ∧
      Flip.Encodes (prune i₀ b₀ true) (Spin.physical H) s ∧
      NR15.Root.Weave.Rated n (t₀.unpack y₀) c.zone (twist Z π) ∧
      Replayed (orderTag n (t₀.unpack y₀)) c.zone (twist Z π) ∧
      Contacts.Remap.Runs.Blocks t₀.count (fun o => ((t₀.unpack y₀).2.1.2 o).1) t₀.cuts ∧
      Pages.Compressed.Tracks (t₀.unpack y₀) t₀.cuts (t₀.addresses y₀) ∧
      t₀.unpack y₀ = t₀.refreshed n x₀ := by
  obtain ⟨r',lab,names,fixed,h,j⟩ := inp.after sp.labels ch view.clean.build.separate
  have z₀ := sp.lasting.across sp.leaves ch (W:=[]) (by simp)
  rw [List.append_nil] at z₀
  rw [← color] at u view res b m reg z₀
  rw [eq] at form
  obtain ⟨clear,hm⟩ := separate sp.labels inp view res form
  have a : Shelf.Ok (renewed i₀ b₀ t₀ (t₀.refreshed n x₀)) c r' φ (twist Z π) q s Q A₀ A :=
    ⟨clear.size,Script.upper_again b,count,u,view.legal,view.cross,clear,fees,names,inp.hid,
      fixed,lab,z₀.2,z₀.1,fun i q => (j i (fun e => q (c.hidden_subset e))).trans (scope i q)⟩
  have f := Script.partition good width match₀ (a.chain pair b rfl width fees good m reg)
  rw [Script.unpack_eq good f]
  exact ⟨r',a,h,j,hm,thaw_rate b count width fees,rehearsed b count width fees,Script.divided good f,Script.tracked good f,rfl⟩

end NR15.Root.Mid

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

open NR15.Root.Weave
variable [NeZero n]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem Scene.painted
    (s : Scene A w L J a c ρ π τ tone Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend emb c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (path : Lineage B D) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (v : Detailed b.notice b.orders b.lit b.cold emb B B.axis (skeleton Γ)
      base b.upper b.tape Δ c D ρ π (forestForm M A₀) u σ π₀ U l₀ Δ.toList H₀
      (b.main M₁ N₁ (cash b.desk board b.mask) rol) (b.ordinary M₁ N₁ old) x' y')
    (pinned : ∀ g, (b.tape.2.1.2 (base g+(Γ g).nodes)).1 = (B.axis g).val)
    (entry : Logged B θ π₀ Γ U O (orderTag n b.tape) base H₀)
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
        c ρ π π₀ (forestForm M A₀) u σ := by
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
  obtain ⟨r',ok,uz,vz,az,rate,play,b₀,c₀,eg⟩ :=
    NR15.Root.Mid.recertify_paint sp scope inp res.pairs pair s₁.uniform sign view r eq flip.board
      tape count width fees good marks reg match₀
  have root : Strong d := (broad.move mov).fill m (fun g _ => inside g)
  have comp := compression ok pair play (root.full ok.tape ok.length) root.ripe
  rw [← sign] at hist s₁
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m.covers,root,⟨z,mov,m⟩,rate,comp,labels,res.pairs,sign,hist,s₁,cost,test,ok,uz,vz,az,b₀,c₀,
    ⟨K,res,view,r,eq⟩,?_⟩
  let x := simulate b.notice.script.1 b.notice.choices
    (b.main M₁ N₁ (cash b.desk board b.mask) rol) (b.ordinary M₁ N₁ old) x' y'
  have tapeEq : (imprint b M₁ N₁ old board rol i₀).old =
      b.notice.script.refreshed n x := eg
  rw [tapeEq]
  refine ⟨v.toInputRules,rfl,?_,?_,v.prepared,v.earlier,?_,?_,?_,data.shares path ev ?_⟩
  · intro o ho
    have he := Script.flags (s:=b.notice.script) (n:=n) (x:=x) ho
    change ((b.notice.script.refreshed n x).2.1.2 o) = _ at he
    ext i
    change ((b.notice.script.refreshed n x).2.1.2 o).2.2.2.2 i.val = true ↔
      b.notice.raw.bit o i.val = true
    rw [he]
    change _ = true ↔ _ = true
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
