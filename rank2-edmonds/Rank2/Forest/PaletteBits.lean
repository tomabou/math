import Rank2.Prime.TreeOrder
import Rank2.Prime.HalfBinary
import Rank2.Prime.FullBinary

/-! Decision mode. Given the scales rᵢ and c, each oriented edge from
i to k needs only two bits. For a common neighbor k, both wedge laws
factor out rₖ, reducing the tests to sixteen unweighted triangle tests.
No division by two and no classification of nonedge labels is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Internal Frag Scan
open Internal.Cut (SelectV PrimeReply)
open Internal.Star (TableW)
variable {m d h : ℕ} {K : Type} [Field K] {W : Cells m K}
    {i j k l o : Fin m} {p q : Fin m → Fin m} {r : Fin m → K} {c : K}
    {half : Bool} {g : Gauge K} {z : Fin d → K} {T : Tariff m} {E : Supply d m}

namespace PaletteBits

def roots (half : Bool) (W : Cells m K) (p q : Fin m → Fin m) : Fin m → K :=
  if half then factors W p q else fun i => gap W i (p i)

def scale (half : Bool) (W : Cells m K) (p q : Fin m → Fin m) (o : Fin m) : K :=
  if half then 1 else coefficient W (fun i => gap W i (p i)) o (q o)

def Square (W : Cells m K) (r : Fin m → K) (c : K) (i j : Fin m) :=
  (H W i j * c)^2 = (r i * r j)^2

def Good (W : Cells m K) (r : Fin m → K) (c : K) (i j : Fin m) :=
  r i ≠ 0 ∧ (Edge W i j → Square W r c i j ∧ (P W j i = 0 ∨ P W j i = r i))

def Sure (W : Cells m K) (r : Fin m → K) (c : K) :=
  c ≠ 0 ∧ ∀ i j, Good W r c i j

theorem sure (hw : Standard W) (hu : ∀ i, r i ≠ 0) (hc : c ≠ 0)
    (he : ∀ ⦃i j⦄, Edge W i j → Square W r c i j) (hb : Binary W r) : Sure W r c := by
  refine ⟨hc,fun i j => ⟨hu i,fun h => ⟨he h,hb ?_⟩⟩⟩
  rintro rfl
  exact h (hw.loop _)

theorem sure_half (hw : Standard W) (hg : Naji.Prime (Edge W)) (hs : Straight W)
    (hp : Reduced W p q) (hf : Half W) (ha : ¬Balanced W) (hm : Mute W (Support.all m))
    (o : Fin m) : Sure W (roots true W p q) (scale true W p q o) := by
  have h := hm.silent hw
  have hr : Pulse.Rigid W := ⟨h,hg,ha⟩
  have h₀ : First W := fun _ _ k hn => hr.first_zero hn.2 k
  have h₁ := hf.magnitude hg hw hs.ext h.angles hp.off (fun i => hw.back (hp.on i))
  have h₂ := (half_binary hf hw hg hs h.angles h₀ hp h₁ (active_roots W p q)).2
  apply sure hw h₁.site one_ne_zero _ h₂
  intro i j he
  simpa only [Square,mul_one] using h₁.on he

abbrev Mark := Bool × Bool
abbrev Pair := Mark × Mark

def signed (a : Mark) (x : K) := if a.1 then x else -x
def bit (a : Mark) (x : K) := if a.2 then x else 0

def Label (W : Cells m K) (r : Fin m → K) (c : K) (a : Mark) (i k : Fin m) :=
  Edge W i k ∧ H W i k * c = signed a (r i) * r k ∧ P W k i = bit a (r i)

theorem labelled (h : Good W r c i k) (e : Edge W i k) : ∃ a, Label W r c a i k := by
  obtain ⟨hs,hb⟩ := h.2 e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hn
  · rcases hb with hb|hb
    · exact ⟨(true,false),e,hp,hb⟩
    exact ⟨(true,true),e,hp,hb⟩
  rw [←neg_mul] at hn
  rcases hb with hb|hb
  · exact ⟨(false,false),e,hn,hb⟩
  exact ⟨(false,true),e,hn,hb⟩

def sum (W : Cells m K) (r : Fin m → K) (a : Pair) (i j : Fin m) :=
  signed a.1 (r i) * gap W j i + signed a.2 (r j) * gap W i j

def diff (W : Cells m K) (r : Fin m → K) (a : Pair) (i j : Fin m) :=
  signed a.1 (r i) * (bit a.2 (r j) - P W i j) -
    signed a.2 (r j) * (bit a.1 (r i) - R W i j)

def Violation (W : Cells m K) (r : Fin m → K) (a : Pair) (i j : Fin m) :=
  Far W i j ∧ ¬(sum W r a i j = 0 ∧ diff W r a i j = 0)

def Bad (W : Cells m K) (r : Fin m → K) (c : K) (a : Pair) (i k j : Fin m) :=
  Label W r c a.1 i k ∧ Label W r c a.2 j k ∧ Violation W r a i j

theorem tests (hw : Standard W) (h : Sure W r c) {a : Pair}
    (he : Label W r c a.1 i k) (hf : Label W r c a.2 j k) :
    (angle W i j k = 0 ∧ first W i j k = 0) ↔
      (sum W r a i j = 0 ∧ diff W r a i j = 0) := by
  have hs : angle W i j k * c = sum W r a i j * r k := by
    unfold angle sum
    linear_combination gap W j i * he.2.1 + gap W i j * hf.2.1
  have hd : first W i j k * c = diff W r a i j * r k := by
    rw [first,hw.reverse he.1,hw.swap j k,he.2.2,hf.2.2,diff]
    linear_combination (bit a.2 (r j) - P W i j) * he.2.1 -
      (bit a.1 (r i) - R W i j) * hf.2.1
  have h₀ (x y : K) (hv : x*c = y*r k) : x = 0 ↔ y = 0 := by
    simpa [mul_eq_zero,h.1,(h.2 k k).1] using (congrArg (fun t => t = 0) hv : (x*c = 0) = (y*r k = 0))
  exact and_congr (h₀ _ _ hs) (h₀ _ _ hd)

theorem necessary (hw : Standard W) (hg : Naji.Prime (Edge W)) (ha : ¬Balanced W)
    (h : Sure W r c) (hm : Mute W (Support.all m)) (a : Pair) (i k j : Fin m) :
    ¬Bad W r c a i k j := by
  have hr : Pulse.Rigid W := ⟨hm.silent hw,hg,ha⟩
  rintro ⟨he,hf,hn,hv⟩
  exact hv ((tests hw h (a := a) he hf).mp
    ⟨hr.silent.angles hn he.1 hf.1,hr.first_zero hn.2 k⟩)

theorem sufficient (hw : Standard W) (h : Sure W r c)
    (hn : ∀ a i k j, ¬Bad W r c a i k j) : Angles W ∧ Wedges W := by
  have ht (i j k : Fin m) (hf : Far W i j) (e : Edge W i k) (f : Edge W j k) :
      angle W i j k = 0 ∧ first W i j k = 0 := by
    obtain ⟨a,he⟩ := labelled (h.2 i k) e
    obtain ⟨b,hf'⟩ := labelled (h.2 j k) f
    apply (tests hw h (a := (a,b)) he hf').mpr
    exact not_not.mp (fun hv => hn (a,b) i k j ⟨he,hf',hf,hv⟩)
  exact ⟨fun i j k hf e f => (ht i j k hf e f).1,fun i j k hf e f => (ht i j k hf e f).2⟩

end PaletteBits
end Rank2.Prime

