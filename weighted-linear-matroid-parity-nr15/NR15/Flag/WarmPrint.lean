import NR15.Flag.VesselPrint
import NR15.Flag.WarmBlack
import NR15.Flag.VesselSilent
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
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
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "read₀" => (((n,1,G),header₀,st,w₀) : Task F)
local notation "before₀" => ((H,B,L₀,Δ,j₀,r₁) : Status F)
local notation "pack₀" => (((n,1,G),header₀,before₀,w₀) : Task F)
local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "ship₀" => (Sail.sailing a H aim₀ q₀)
local notation "layout₀" => (Torch.pairs a q₀)

local notation "left₀" => (Torch.paper a q₀ layout₀ false)
local notation "right₀" => (Torch.paper a q₀ layout₀ true)
local notation "row₀" => (L₀ (Torch.code (Fin.val q₀) false))
local notation "row₁" => (L₀ (Torch.code (Fin.val q₀) true))
local notation "job₀" => (((ship₀,left₀,G,row₀,B),ξ,Δ) : Hearth.Job F)
local notation "req₀" =>
  (((job₀,Torch.audience q₀ false,S*h,l),L₀) : Hearth.Demand F)

variable {W₂ : Chamber.Cell F N m} {D₂ : Station.Stroke F N}
    {result : Hearth.Seal F} {out : Copper.Reply F}
    (heavy : Beat p q q₀ false n)
    (means : Chamber.Means δ p code.1 R h S L J l)
local notation "response₀" => (black pack₀ (result,out))
local notation "due₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)

variable {old : Copper.Reply F}
local notation "warm₀" => ((req₀,old) : Warm.Request F)

theorem warmed_effect
    (lit : Warm.dark warm₀ = (result,out)) :
    result.1 = Hearth.close job₀ (out,Copper.entry (Hearth.order job₀,out)) := by
  rw [← show (Warm.dark warm₀).1 = result from congrArg Prod.fst lit,
    ← show (Warm.dark warm₀).2 = out from congrArg Prod.snd lit]
  rfl

include r₀ stamp focus heavy
theorem warmed_print
    (spent : Warm.Price warm₀ δ due₀)
    (lit : Warm.dark warm₀ = (result,out))
    (witness : Black r₀ q₀ A pay s V C aim₀ B H W₀ W₁ out E D)
    (tags₀ : out.2.2.2.2 = result.1.2.1)
    (pos : W₀.pivot = pick q₀)
    (level : W₀.level = Fold.bot q₀+1)
    (phase : Δ = W₀.shift)
    (cap : W₀.limit = Wharf.beginAt aim₀)
    (ok : Chamber.Done s (fun i => ξ i.val) E V job f p q₀ code.1 J l W₀ W₁
      D page B k Ψ false result)
    (shell : Coffer p code.1 t₀ s ξ E V Ψ q₀ false W₁ D result.1.2.1 result.2)
    (link : 0 < n → Station.Joined (Chamber.node x E W₀) D₂ D)
    (entry₀ : Foam.Adds s ξ (Chamber.node x E W₀).chart.dom D P) :
    Warm.Price (demand pack₀,old) δ due₀ ∧
    black pack₀ (Warm.dark (demand pack₀,old)) = response₀ ∧
    response₀.1.1.2.1 = B ∧ Untouched pack₀ response₀ ∧
    Printed C A r₀ pay s V ξ code t₀ pick E Ψ q₀ false W₀ W₁ D B n J l D₂ P response₀ := by
  have b₁ : (note response₀.2 n).1 = (req₀,out) :=
    (latest_black pack₀ (result,out)).trans
      (congrArg (fun j => (j,out)) (demand_eq r₀ stamp focus heavy))
  have seen : stored C A r₀ pay s V ξ code t₀ pick q₀ false W₀ W₁ B result.1.2.1
      (note response₀.2 n) D E := by
    unfold stored
    simp only [Bool.false_eq_true,ite_false,b₁]
    have h₁ := ok.writes.symm.trans (warmed_effect lit)
    refine ⟨witness,?_,tags₀,?_,?_,?_,phase,?_,?_⟩ <;> try first | rfl | trivial
    · rw [← phase]
      exact congrArg (fun v : Hearth.Effect F => v.2.2.1) h₁
    exact congrArg (fun v : Hearth.Effect F => v.1.1.1) h₁
  refine ⟨?_,?_,?_,?_,printed (u:=response₀) r₀ heavy ok shell seen pos level (fun _ => cap) link entry₀⟩
  · rw [demand_eq r₀ stamp focus heavy];exact spent
  · rw [demand_eq r₀ stamp focus heavy,lit]
  · rw [← lit]
    rfl
  rw [← lit]
  intro i t k j
  rw [ids_eq heavy] at t
  exact quiet (a:=Warm.base warm₀) t k j

end NR15.Flag.Aux.Vessel


