import NR15.Flag.SailChoice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sail
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
open Ridge

variable {M : Fold.Panel F} {z : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y : Fin N → Fin N → F} {b : ℕ}

local notation "work₀" => (Prod.mk (Ridge.index x) q.val)


local notation "chart₀" => (((Ridge.index x),σ,τ,code) : Chart F)



variable {u : Agenda F}
    {B' : Mem (Mix.Reg F N)} {v : Survey F}
    {Y₀ : Fin N → Fin N → F}
local notation "packet₀" => ((u,plan work₀) : Survey F)


open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ} {δ : ℝ}
    (r₀ : Profile M x job f)
    (dye : Paint x s) (grows : Growing N x 0) (calendar : Begins x A job f pay s V 0)
    (leaves : Identifies M Z m)
    (wide : max N m ≤ code.1)
    (age : Clock p t₀ b)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (worth : ∀ q : Fold.Slot x, Bottom.Worth p q (pick q))
    (raw : ∀ u (j : Fin N), Beam.want s u j → ∃ v, Q u (Epoch.raw code j.val) v)
    (supply : ∀ a : Fold.Slot x, rank p a < rank p q →
      ∀ u i, i ∈ Bundle.pool (z a.val).1 u → ∃ v, Q u i v)
    (lower : ∀ a : Fold.Slot x, rank p a < rank p q →
      Available x V s (Fold.top a) (Fold.hub p a) (z a.val)
        Z (Zone.endAt code.1 (address code.1 p t₀ a)) (W a))
    (key : ∀ i : Fin N, ξ i.val = Zone.physical code.1 i.val)
    (rem : Ramp.Remote code.1 (rank p q) ξ Q)
local notation "agenda₀" => ((chart₀,M,z,ξ,Level.count x) : Agenda F)


theorem address_high (p : Level.Sound N x) (r : Fold.Slot x)
    (t : Fold.Slot x → ℕ) (K : ℕ) :
    K ≤ Zone.openAt K (address K p t r) := Nat.le_add_left _ _

theorem routing (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val) (q : Fold.Slot x) :
    route agenda₀ q.val = sailing M z (heading code p t₀ pick q) q :=
  ship_at stamp focus p q M z

include r₀ dye grows calendar leaves wide age stamp focus worth raw supply lower

theorem prepared (a : Fold.Slot x) (w : under p q a) :
    load agenda₀ a.val (Ridge.rows p q false) ∧
      ∀ d, Foam.Exactly p a (landing p s E ξ Q Y₀ agenda₀ pick a d)
        (printed agenda₀ a d) := by
  have e := grows (Fold.bot a) (Nat.zero_le _) (Fold.hub r₀.sound a)
    (Fold.wide (Fold.depth r₀.sound a) le_rfl)
  obtain ⟨U,H,u,D,R,y,h,P,T,z₁,q₁,h₁⟩ := calendar _ (Nat.zero_le _) ⟨_,e⟩
  have y₁ := h₁.same (Fold.in_core.mp (Fold.bottom r₀.sound a))
  have c : Bottom r₀.sound a A job f pay V T z₁ q₁ (R.ofAxis (Fold.hub r₀.sound a)) :=
    ⟨h₁,y₁,by rw [y₁];exact e⟩
  obtain ⟨j,b',t⟩ := Bottom.elect r₀ c (worth a)
  let w₀ := heading code p t₀ pick a
  let n := Wharf.beginAt w₀
  have b₁ : max N m ≤ n := wide.trans (address_high p a t₀ code.1)
  have h : Wharf.center w₀ = Bottom.name j := congrArg Fin.val t.symm
  have inputs (u : Fold.Slot x) (f₀ : Fold.Child p a u) (k₀ : rank p u < rank p a) :
      Available x V s (Fold.top u) (Fold.hub p u) (z u.val) Z n (W u) := by
    have z' := lower _ (k₀.trans_eq w.2.1.symm)
    have j : address code.1 p t₀ a ≤ n := by
      change _ ≤ Zone.openAt code.1 (address code.1 p t₀ a)
      unfold Zone.openAt Zone.start Zone.mark;omega
    exact z'.grow (fun _ _ => rfl)
      ((age.before ((le_max_left N m).trans wide) (age.earlier f₀)).trans j) le_rfl
  have h₀ := Bottom.rehearsed (ξ:=ξ) (Y₀:=Y₀)
    r₀ dye leaves b₁ c b' h inputs raw
      (fun u _ g => supply u (g.trans_eq w.2.1.symm))
  have v := routing (M:=M) (z:=z) (ξ:=ξ) (code:=code) (p:=p) stamp focus a
  have l : #(Fold.Core p a) ≤ Ridge.rows p q false :=
    (card_le_card (Fold.shrink _ _)).trans (w.monotone (c:=false))
  have ids := r₀.more a
  constructor
  · refine ⟨ids.fringe.card.trans_le ((card_le_card sdiff_subset).trans
      (w.monotone (c:=false))),ids.core.card.trans_le l,?_⟩
    rw [ticket,v]
    exact h₀.2.trans l
  intro d
  cases d
  · simp only [landing,printed,shelf,ticket,Foam.projected,v,Bool.false_eq_true,ite_false]
    rw [← t]
    exact h₀.1
  exact Foam.white ids.fringe dye E ξ

include key rem
theorem ready :
    Decked p q code.1 s E ξ Q Y₀ agenda₀ pick := by
  have e := prepared (ξ:=ξ) (E:=E) (Y₀:=Y₀) r₀ dye grows calendar leaves wide age stamp focus
    worth raw supply lower
  exact ⟨key,rem,Bottom.Worth.linked worth q,fun a g => (e a g).1,fun a g => (e a g).2⟩

end NR15.Flag.Aux.Sail
