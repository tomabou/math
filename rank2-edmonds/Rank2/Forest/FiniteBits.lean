import Rank2.Forest.PaletteTests

/-! The decision-only tests have a constant number of unweighted
Boolean searches. Both the full and the bipartite cases use this branch. -/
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
open Atomic

variable [DecidableEq K]

def inspect (half : Bool) (E : Supply d m) : TestRefs d m :=
  Frag.seek (fun t : Fin m × Fin m => missingF half E.o t.1 t.2)
    (fun _ => stop E.o) (pass E.o)

theorem inspect_ok (hu : Mode half W p q) (hr : Ready g h z W)
    (hc : scale half W p q E.o ≠ 0)
    (hf : Mute W (Support.all m) → Sure W (roots half W p q) (scale half W p q E.o)) :
    Executes T g h 2 (inspect half E) ((z,W),p,q)
      (Check W 6 (Sure W (roots half W p q) (scale half W p q E.o))) := by
  apply Executes.find (n := 1)
    (P := fun t => ¬Good W (roots half W p q) (scale half W p q E.o) t.1 t.2)
    (fun t => missing_ok hu hr E.o t.1 t.2) (by decide) (count_two m)
  · intro t ht
    exact decline _ (fun hm => ht ((hf hm).2 t.1 t.2))
  intro hn
  exact accept _ ⟨hc,fun i j => not_not.mp (hn (i,j))⟩

def sweep (half : Bool) (E : Supply d m) : List Pair → TestRefs d m
  | [] => pass E.o
  | a::as => chain (runOne half E a) (sweep half E as)

theorem sweep_ok (ha : Available E T false) (hu : Mode half W p q)
    (hr : Ready g h z W) (hw : Standard W) (hg : Naji.Prime (Edge W)) (hb : ¬Balanced W)
    (hs : Sure W (roots half W p q) (scale half W p q E.o)) (as : List Pair) :
    Executes T g h (7*as.length+1) (sweep half E as) ((z,W),p,q)
      (Check W 6 (∀ a ∈ as, ∀ i k j, ¬Bad W (roots half W p q) (scale half W p q E.o) a i k j)) := by
  induction as with
  | nil => exact accept _ (by simp)
  | cons a as ih =>
    rw [List.length_cons,show 7*(as.length+1)+1 = 6+(1+(7*as.length+1)) by omega]
    apply then_check (runOne_ok ha hu hr hw hg hb hs a)
    intro hv
    apply ih.imp
    intro y hy
    apply hy.imp
    intro hl a' he
    rcases List.mem_cons.mp he with rfl|he
    · exact hv
    exact hl a' he

def marks (half : Bool) (E : Supply d m) : TestRefs d m :=
  chain (inspect half E) (sweep half E (Merge.Formula.indices Pair))

theorem marks_ok (ha : Available E T false) (hu : Mode half W p q)
    (hr : Ready g h z W) (hw : Standard W) (hg : Naji.Prime (Edge W)) (hb : ¬Balanced W)
    (hc : scale half W p q E.o ≠ 0)
    (hf : Mute W (Support.all m) → Sure W (roots half W p q) (scale half W p q E.o)) :
    Executes T g h 10000 (marks half E) ((z,W),p,q) (Check W 6 (Angles W ∧ Wedges W)) := by
  let as : List Pair := (Merge.Formula.indices Pair)
  have hlen : as.length = 16 := by
    simp only [as,Online.size_indices,Pair,Mark,Fintype.card_prod,Fintype.card_bool]
  apply Executes.mono (n := 2+(1+(7*as.length+1))) _ (by omega)
  apply then_check (inspect_ok hu hr hc hf)
  intro hs
  apply (sweep_ok ha hu hr hw hg hb hs as).imp
  intro y hy
  exact hy.imp (fun hh => sufficient hw hs (fun a => hh a (by simp [as])))

end PaletteBits
open PaletteBits

def full_bits (E : Supply d m) : TestRefs d m := marks false E

theorem full_bits_ok [DecidableEq K] (ha : Available E T false) (hr : Ready g h z W)
    (hw : Standard W) (hg : Naji.Prime (Edge W)) (_hs : Straight W)
    (hp : Reduced W p q) (hf : Full W)
    (hm : Magnitude W (fun i => gap W i (p i))
      (coefficient W (fun i => gap W i (p i)) E.o (q E.o)))
    (hb : Mute W (Support.all m) → Binary W (fun i => gap W i (p i))) :
    Executes T g h 10000 (full_bits E) ((z,W),p,q) (Check W 6 (Angles W ∧ Wedges W)) := by
  have hu : Mode false W p q := by simp [Mode]
  have h' : ¬Balanced W := fun h => hf (hp.off E.o) (h E.o _)
  exact marks_ok ha hu hr hw hg h' hm.common
    (fun h => sure hw hm.site hm.common hm.on (hb h))

def half_bits (E : Supply d m) : TestRefs d m := marks true E

theorem half_bits_ok [DecidableEq K] (ha : Available E T false) (hr : Ready g h z W)
    (hw : Standard W) (hg : Naji.Prime (Edge W)) (hs : Straight W)
    (hp : Reduced W p q) (hf : Half W) (ha' : ¬Balanced W) :
    Executes T g h 10000 (half_bits E) ((z,W),p,q) (Check W 6 (Shadow W)) := by
  have hu : Mode true W p q := fun _ => ⟨hf,hp⟩
  apply (marks_ok ha hu hr hw hg ha' one_ne_zero
    (fun h => sure_half hw hg hs hp hf ha' h E.o)).imp
  exact fun _ h => h.imp (fun ⟨a,b⟩ => hf.shadow hw hg hs a (hs.first hw b))

end Rank2.Prime

