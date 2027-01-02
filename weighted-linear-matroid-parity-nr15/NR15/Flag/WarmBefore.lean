import NR15.Flag.VesselPrepare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


open NR15.Flag.Aux.Wharf
variable {p₀ : Route} {r₀ : ℕ}
    (shape : Spec (((M,a.val),n,U₀),p₀) C name b r₀)
    (low : n ≤ beginAt p₀)
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux
variable {G : Grid F} {V : Mem F} {I : Ids}
local notation "page₀" => (Torch.paper M a I false)
local notation "desk₀" => (bench (boat₀,page₀,G,V,Z))



open NR15.Flag.Numerical NR53.Branched.Rescan.Period
variable {alt : Alt A} {E : Pullback F N} {Q₀ : Mix.Reg F N}
    {t₀ : Fold.Slot x → ℕ} {a₁ : Fold.Slot x}
    {z₀ : Mem Card} {cut : ℕ} {Y₀ : Fin N → Fin N → F}
    (walk : Tide x A τ f pay s y alt E 0)
    (broad : Bound.Broad N x)
    (remote : Vessel.OutsideData r.sound a₁ y s E Y₀ Q₀ p₀.1 t₀ z₀ Z' cut)
    (current : Ridge.under r.sound a₁ a)
    (keep : TagTree.Agrees Z' Z cut)
    (rate : ∀ a', Fold.Child r.sound a a' →
      Zone.endAt (Aux.Wharf.N p₀) (Ridge.address (Aux.Wharf.N p₀) r.sound t₀ a') ≤ n)
    (old : ∀ a', Fold.Child r.sound a a' → Ridge.rank r.sound a' < Ridge.rank r.sound a →
      U₀ a'.val = z₀ a'.val)
local notation "g₀" => (Fold.bot a + 1)
local notation "live₀" => (Aux.Wharf.live boat₀)
local notation "base₀" => (fromBook (b₁) U₀ (name l))
local notation "weight₀" => (amount r a z k (limit (Profile.sound r)) l)
local notation "curve₀" => (Vessel.Docked x y s g₀ (tip l) base₀ Z n weight₀)

variable {party : ↥(TF.Children z k) → Chamber.Cell F N m}
    (signed : ∀ l : ↥(TF.Children z k), Vessel.Landed x y s (Fold.bot a+1)
      (tip l) (fromBook (M,a.val) U₀ (name l)) Z n
      (amount r a z k (limit r.sound) l) (party l))
    (visits : ∀ l : ↥(TF.Children z k), l ≠ b → Vessel.Docked x y s (Fold.bot a+1)
      (tip l) (fromBook (M,a.val) U₀ (name l)) Z n
      (amount r a z k (limit r.sound) l) (party l) E Y₀ Q₀
      (Aux.Wharf.live (((M,a.val),n,U₀),p₀) (name l)))
local notation "data₀" => (Chamber.Cell.data ∘ party)
local notation "arm₀" => (fun l => Chamber.Cell.value (party l))

variable {S₀ : Chamber.Cell F N m}
    (chosen : Vessel.Landed x y s (Fold.bot a+1) (tip b) (fromBook (M,a.val) U₀ (name b))
      Z n (amount r a z k (limit r.sound) b) S₀)

variable {ξ : Mem ℕ} {P₀ : Mix.Reg F N}
    {D₀ : Fin N → Fin N → F} {X : ∀ l, Fin (C l).n → Fin N → F}
    (authed : ∀ u, Fold.Child r.sound a u →
      Crossing.support (U₀ u.val).1 false ⊆ Ridge.keepers (Aux.Wharf.N p₀) r.sound t₀ u)
local notation "start₀" =>
  (Core.View.enter (Fold.bot a) C b D₀ X (target boat₀) (Chamber.Cell.shift S₀) (beginAt p₀))
local notation "extra₀" => (extension a (Profile.sound r) b)
local notation "early₀" => (Foam.lines s ξ extra₀ ((E g₀) ∘ D₀))
local notation "late₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)
local notation "meta₀" => (Prod.mk ((M,(Fin.val a)),n,z₀) p₀)
local notation "entries₀" => (arriving s ξ Q₀ meta₀ (Profile.sound r) a (tip b) Y₀)

variable {clock₀ : ℕ} (age : Ridge.Clock r.sound t₀ clock₀)
    (dims : N ≤ Aux.Wharf.N p₀)
    (bound : ∀ i : Fin N, Epoch.raw p₀.1 i.val < 3*Aux.Wharf.N p₀)
    (inj : Function.Injective (fun i : Fin N => Epoch.raw p₀.1 i.val))
    (ab : center p₀ = name b)
    (label : Aux.Wharf.base p₀ = Ridge.address (Aux.Wharf.N p₀) r.sound t₀ a)
    (tag : Aux.Wharf.last p₀ = Ridge.previous (Aux.Wharf.N p₀) r.sound t₀ a)
    (target₀ : S₀.packet = target (((M,a.val),n,U₀),p₀))
    (start : n = beginAt p₀)

include r c current remote walk broad light leaves room keep rate old
theorem supply_before
    (lower : ∀ a', Fold.Child r.sound a a' → Fold.hub r.sound a' = tip l →
        Ridge.rank r.sound a' < Ridge.rank r.sound a) :
    ∃ W₀, curve₀ W₀ E Y₀ Q₀ (live₀ (name l)) := by
  by_cases h : z.hubs.Broad l.val
  · obtain ⟨a',d,v⟩ := c.lower h
    have b := lower a' d v
    have ok :
        ∃ W, Vessel.Docked x y s (Fold.top a') (Fold.hub r.sound a') (z₀ a'.val) Z
          n (limit r.sound a') W E Y₀ Q₀ (Bundle.name (z₀ a'.val).1) := by
      have f := b.trans_eq current.2.1.symm
      obtain ⟨W,w,h,t⟩ := remote.completed a current a' d f
      have l := remote.owned a current a' d f
      exact ⟨W,w.grow (fun i a₁ => keep i (a₁.trans_le l)) (rate _ d),
        fun j m => t j (Fold.in_body.mpr m),h⟩
    rw [d.1,v] at ok
    have g : fromBook (b₁) U₀ (name l) = z₀ a'.val := by simp [fromBook,index r c d v,old _ d b]
    have f : live₀ (name l) = Bundle.name (z₀ a'.val).1 := by
      funext j
      simp [Aux.Wharf.live,index r c d v,prior,cardAt,g]
    rw [f,g,amount_eq r c d v]
    exact ok
  have h₀ : ¬ IndexStack.wide (tip l) (Level.cell x g₀ (tip l)) := by
    rintro ⟨i,j,m,t,a,b,f⟩
    exact h ⟨i,j,(c.u.child c.room l _).mp m,(c.u.child c.room l _).mp t,a,b,f⟩
  have e : l.val ∈ z.boss ⁻¹' T := by
    change z.boss l.val ∈ T
    rw [l.prop]; exact c.live
  obtain ⟨d,v,t⟩ := c.u.calendar.short r (Calendar.lower c.u.data c.u.calendar c.u.safe)
    c.u.outer c.u.next e (c.u.enters c.room l).1 h₀
  have ok := Vessel.tiny_dock r walk broad light leaves room remote.raw v t h₀
    (remote.leaf a current (tip l) (c.centers.mpr ⟨l,rfl⟩) h₀)
  have f : live₀ (name l) = Epoch.raw p₀.1 ∘ base₀.2 := by
    funext j
    simp [Aux.Wharf.live,leaves_only r c h,cardAt]
  rw [f,amount_zero r c h]
  have g : base₀ = tiny M g₀ (name l) := by
    rw [fromBook,ite_eq_left (leaves_only r c h),depth_at r c]
  rw [g]
  exact ok

include r c current remote walk broad light leaves room keep rate old chosen best
theorem board_before :
    ∃ party : ↥(TF.Children z k) → Chamber.Cell F N m,
      party b = S₀ ∧
      (∀ l, Vessel.Landed x y s g₀ (tip l) (fromBook (M,a.val) U₀ (name l))
        Z n (amount r a z k (limit r.sound) l) (party l)) ∧
      (∀ l, l ≠ b → Vessel.Docked x y s g₀ (tip l) (fromBook (M,a.val) U₀ (name l))
        Z n (amount r a z k (limit r.sound) l) (party l) E Y₀ Q₀ (live₀ (name l))) := by
  have go (l : ↥(TF.Children z k)) (e : l ≠ b) :=
    supply_before (l:=l) (p₀:=p₀) r light leaves room c walk broad remote current keep rate old
      (fun a' u h => level_below r c best e u h)
  let party (l) := if e : l=b then S₀ else (go l e).choose
  have sit : party b = S₀ := dite_eq_left rfl
  have v (l : ↥(TF.Children z k)) (e : l ≠ b) :
      Vessel.Docked x y s g₀ (tip l) (fromBook (M,a.val) U₀ (name l))
        Z n (amount r a z k (limit r.sound) l) (party l) E Y₀ Q₀ (live₀ (name l)) := by
    rw [show party l = (go l e).choose from dite_eq_right e]
    exact (go l e).choose_spec
  refine ⟨party,sit,?_,v⟩
  intro l
  by_cases e : l=b
  · rw [e,sit]
    exact chosen
  exact (v l e).toLanded

include r c current remote walk broad light leaves room keep rate old best chosen authed age
    dims bound inj ab label tag target₀ start
theorem load_before :
    ∃ C θ D₀ X, Boarded r a y b U₀ p₀ Z E ξ t₀ S₀ entries₀ C θ D₀ X := by
  obtain ⟨party,b₁',signed,visits⟩ :=
    board_before r light leaves room c best walk broad remote current keep rate old chosen
  choose θ w using (fun j => (signed j).card)
  let C := Chamber.Cell.data ∘ party
  have t : Spec boat₀ C Bottom.name b (Ridge.rank r.sound a) := by
    apply certified r light c w best age dims bound inj authed ab label
    · rw [tag,label];exact age.previous_low dims
    · rw [tag];exact Ridge.prior_clear
    rw [tag];exact Ridge.has_prior
  subst n
  refine ⟨C,θ,composite z k party,fun l => (party l).value,w,t,authed,together r c signed,
    fun l => (signed l).under,?_,covered r c best old signed visits t⟩
  subst S₀
  exact Vessel.keep_rows chosen.lev chosen.pin target₀
    (fun _ e => (on_child (party:=party) r c e).symm)

end Bottom
end NR15.Flag.Ordered
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F}
    {y z : ℝ}

variable {a : Fold.Panel F} {z₀ : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F} {b : ℕ} {G L₀ : Grid F}
    {st : Status F} {w₀ : Cassette.Record F}
    {B : TagTree.Array} {H : Mem Card}
    {Δ : ℤ} {j₀ : ℕ} {r₁ : Bundle.Packet}
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ}
    (r₀ : Profile a x job f)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (g : Ridge.Beat p q q₀ d n)
open Ordered.Pale

variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
    {Ψ : ℕ → Dual F (Fin N → F)} {page : Page F}
open Ridge NR53.Skew.Hubs NR53.Wedge

variable {w : Cassette.History F} {Z₁ : TagTree.Array}
    {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Station.Stroke F N}
    {Y : Station.Node F N}

variable {X₀ : Mem (Chamber.Cell F N m)}
    {r₁' : Profile a x job f}
    {w₁ : Cassette.History F}
    {tag : TagTree.Array}

variable {B' : Mem (Mix.Reg F N)} {shelf : Ramp.Rack.ListAt}

variable {cut : ℕ} {seed : Chamber.Cell F N m}
    {L₂ : Grid F}

variable (v : Position C A r₁' pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H B L₀ w₀)
    (ahead : Ahead p q code.1 t₀ cut n)
    (piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B n J l (D₀ (n-1)) (B' n) u)
    (prior : Chamber.face (X₀ n) = Chamber.face W₀)
    (small : (X₀ n).limit ≤ W₀.limit)
    (ρ : Ramp.Rota p q code.1 s ξ pick Q shelf B')
    (means : Chamber.Means δ p code.1 R h S L J l)
    (off : Outside p q₀ d ξ W₁ L₀ u.1.2)
    (retain : ∀ i < n, note u.2 i = note w₀.2 i)
    {w₂ : Cassette.Record F}


open Bottom
variable {clock₀ : ℕ}
    (age : Clock p t₀ clock₀)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0) (dye : Paint x s)
    (heavy : Beat p q q₀ false n)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "boat₀" => (Sail.sailing a H aim₀ q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)

variable (outside : Vessel.OutsideData p q V s E Y₀ Q code t₀ z₀ Z cut)
    (linked : Ridge.Linked p q pick)

open NR53.Branched.Rescan.Period
variable {alt : Alt A} (walk : Tide x A job f pay s V alt E 0)
    (broad : Bound.Broad N x)
    (dims : N ≤ code.1) (high : m ≤ code.1)
    (leaves : Identifies a Z m) (size : m ≤ cut)
    (bound : ∀ i : Fin N, Epoch.raw code i.val < 3*code.1)
    (inj : Function.Injective (fun i : Fin N => Epoch.raw code i.val))
    (begin₀ : Seeded a p q s V E Ψ ξ code t₀ pick z₀ Z L₂ seed)
    {U₁ H₁ : Type} [Fintype U₁]
    {D' : Skew.Family F (Fin N) U₁} {R' : Hubs D' H₁}
    {p' : Fin N → ℤ} {h' : Fin N → Pile F}
    {P' : H₁ → FamilyOut F (Fin N)} {T' : Set H₁}
    {z' : Layer R' p' s h' P'} {q' : z'.Tops → Tagged F (Fin N) (Fin m)} {k' : H₁}
    {b' : ↥(TF.Children z' k')}
    (c : Bottom p q₀ A job f pay V T' z' q' k')
    (best : Best p q₀ z' k' b')
    (tip₁ : tip b' = pick q₀)

local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "inputs₀" => (arriving s ξ Q first₀ p q₀ (pick q₀) Y₀)

include v age cal inc dye heavy dims begin₀ c best tip₁
omit age cal inc begin₀ in
include outside walk broad high leaves size bound inj in
theorem embark_before (u : Bow a p q₀ s V E Ψ ξ code t₀ pick H B L₀ (X₀ n))
    (age₀ : Clock p t₀ clock₀) :
    ∃ C θ D₁ X, Boarded r₁' q₀ V b' H aim₀ B E ξ t₀ (X₀ n) inputs₀ C θ D₁ X := by
  have h (a' : Fold.Slot x) (eq : Fold.Child p q₀ a') :
      Zone.endAt code.1 (Ridge.address code.1 p t₀ a') ≤ dock₀ :=
    (age₀.before dims (age₀.earlier eq)).trans (by
      change _ ≤ Zone.openAt code.1 (address code.1 p t₀ q₀)
      unfold Zone.openAt Zone.start Zone.mark
      omega)
  have g : max N m ≤ dock₀ := (max_le dims high).trans (Sail.address_high p q₀ t₀ _)
  have signed := u.signed
  rw [← tip₁] at signed
  have w := Bottom.load_before (ξ:=ξ) (p₀:=aim₀) r₁' dye (leaves.grow v.former size)
    g c best walk broad outside heavy.sub v.former h
    (fun _ _ h => remote_left v heavy h) signed (child_owned v heavy outside)
    age₀ dims bound inj (congrArg Fin.val tip₁.symm) rfl rfl u.list rfl
  rw [← tip₁]
  exact w

end NR15.Flag.Aux.Vessel

