import NR15.Root.VaultScatter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
def place (s t : Stack) (B : Grid F) (f : ℕ → ℕ → F) :=
  scatter s B fun i => scatter t (fun _ => 0) (f i)

def unfoldRows (s t : Stack) (M : Grid F) :=
  place s t (place t s (fun _ _ => 0) (fun j i => -M i j)) M

theorem place_on (u : Stack.Lists s (U.image e)) (v : Stack.Lists t (T.image e))
    {f : ℕ → ℕ → F} (h : a < s.1) (w : b < t.1) :
    place s t A f (s.2 a) (t.2 b) = f a b := by
  rw [place,scatter_on u h,scatter_on v w]

theorem place_off (u : Stack.Lists s (U.image e)) {f : ℕ → ℕ → F}
    (h : a ∉ U.image e) : place s t A f a = A a :=
  scatter_off u h

theorem absent (u : Pointed e S s) (h : i ∈ S) (m : T ⊆ S) (v : i ∉ T) :
    e i ∉ T.image e := by
  intro w
  obtain ⟨j,y,d⟩ := mem_image.mp w
  exact v (u.1 (m y) h d ▸ y)

def Covered (K : Matrix I I F) (S U : Finset I) :=
  ∀ i ∈ S, ∀ j ∈ S, i ∉ U → j ∉ U → K i j = 0

def Contains (e : I → ℕ) (K : Matrix I I F) (U T : Finset I) (s t : Stack)
    (A : Grid F) :=
  ∀ i ∈ U, ∀ j ∈ T, ∀ a < s.1, ∀ b < t.1, s.2 a = e i → t.2 b = e j → A a b = K i j

theorem Contains.entry (d : Contains e K U T s t A)
    (u : Pointed e U s) (v : Pointed e T t)
    (h : i ∈ U) (w : j ∈ T) :
    place s t L A (e i) (e j) = K i j := by
  obtain ⟨a,p,x⟩ := u.2.exists (mem_image_of_mem e h)
  obtain ⟨b,q,y⟩ := v.2.exists (mem_image_of_mem e w)
  rw [← x,← y,place_on u.2 v.2 p q,d i h j w a p b q x y]

theorem Contains.unpack (d : Contains e K U T s t A) (u : Pointed e U s) (v : Pointed e T t)
    (g : Covered K T U) (a₀ : Alt K) (m : U ⊆ T) (h : i ∈ T) (w : j ∈ T) :
    unfoldRows s t A (e i) (e j) = K i j := by
  by_cases p : i ∈ U
  · exact d.entry u v p w
  rw [unfoldRows,place_off u.2 (absent v h m p)]
  obtain ⟨a,y,x⟩ := v.2.exists (mem_image_of_mem e h)
  rw [← x,place,scatter_on v.2 y]
  by_cases b : j ∈ U
  · obtain ⟨k,o,z⟩ := u.2.exists (mem_image_of_mem e b)
    rw [← z,scatter_on u.2 o,d j b i h k o a y z x,a₀.entry i j]
  rw [scatter_off u.2 (absent v w m b),g i h j w p b]

end NR15.Root.Vault
