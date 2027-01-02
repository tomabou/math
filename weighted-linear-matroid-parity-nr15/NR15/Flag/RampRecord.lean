import NR15.Flag.Ramp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

variable {d : Issue F} {T : Tape F} {X : Mix.Shelf} {H : Mix.Reg F N} {dir : Bool}

structure Archive (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (n : ℕ) (T₀ : ℕ → Station.Node F N) (D₀ : ℕ → Stroke F N)
    (T : Tape F) (X : Mix.Shelf) : Prop where
  entries : ∀ i < n, T.1 i = (D₀ i).entry
  rows : ∀ c, Beam.Lists uid s c (T₀ n).chart.dom (Mix.get X c)

def query (T : Tape F) (X : Mix.Shelf) (o t M : ℕ) (dir : Bool) (l : ℕ) : Issue F :=
  (((T,o,t),X),M,dir,l)

variable (v : Course p q K J l n s uid T₀ D₀ T.2)
    (y : Archive s uid n T₀ D₀ T X)
    (ext : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (w : Moor.incoming s uid T₀ D₀ o (o+t) ≤ H)
    (z : Chamber.Price p R h S L K J l)
    (a₀ : o+t ≤ n)
    (d₀ : ∀ c, (Mix.get X c).1 ≤ Ridge.rows p q c)

include v ext y w a₀ in
theorem file :
    File s uid n T₀ D₀ H (Zone.arms K (Ridge.rank p q)) (query T X o t M dir l) := by
  refine ⟨v.sequence,v.reserve.control ext,v.offers,y.entries,y.rows,a₀,
    (fun _ _ u => (v.each _ (u.trans_le a₀)).demand),?_⟩
  intro i b u c j a h
  exact w c j a ⟨i,b,u,Or.inl h⟩

include v z d₀ a₀ in
theorem frame (height : 6 * (Ridge.finish p q + 1) ≤ S*h)
    (pos : ∀ c, 0 < (Mix.get X c).1) :
    Cloth.Frame S h L (Ridge.rows p q) n T₀ D₀ (query T X o t (S*h) dir l) :=
  Cloth.Limits.frame (d:=query T X o t (S*h) dir l) v.limits
    v.sequence z.level a₀ d₀ height rfl z.tests pos

include v z d₀ in
theorem localSize (u : i ≤ n) :
    Cloth.Local S (Ridge.rows p q) (Mix.owners X i (Station.Node.list ∘ T₀)) :=
  Cloth.Limits.local_size (d:=query T X 0 n (S*h) false l) v.limits
    z.level d₀ v.sequence u
end NR15.Flag.Aux.Ramp
