import LDMI.Dual
import LDMI.Frame
import Mathlib.Data.Finset.Max

/-! The inclusion forest and the two exposed coordinates of each flower. -/

open Finset
open scoped symmDiff
namespace LDMI

variable {V K W : Type*} [DecidableEq V]
  {f : Frame V} {d : Dual V W} {b h k x : V} {J S : Finset V}

namespace Dual
def bag (d : Dual V W) (h : V) := insert h (d.inside h)
def below (d : Dual V W) (h : V) := d.cuts ∩ d.inside h
def reals (d : Dual V W) (f : Frame V) (h : V) := f.real ∩ d.inside h
def top (d : Dual V W) (J : Finset V) := J.filter fun h => ∀ k ∈ J, h ∉ d.inside k

@[simp, grind =] theorem mem_bag : x ∈ d.bag h ↔ x = h ∨ x ∈ d.inside h := mem_insert
@[simp, grind =] theorem mem_below : k ∈ d.below h ↔ k ∈ d.cuts ∧ k ∈ d.inside h := mem_inter
@[simp, grind =] theorem mem_reals : x ∈ d.reals f h ↔ x ∈ f.real ∧ x ∈ d.inside h := mem_inter
@[simp] theorem mem_top : h ∈ d.top J ↔ h ∈ J ∧ ∀ k ∈ J, h ∉ d.inside k := mem_filter

theorem under (d : Dual V W) (h : V) : d.inside h ⊆ d.bag h := subset_insert ..
theorem center (d : Dual V W) (h : V) : h ∈ d.bag h := mem_insert_self ..
theorem below_sub (d : Dual V W) (h : V) : d.below h ⊆ d.cuts := inter_subset_left
end Dual

structure Lam (f : Frame V) (d : Dual V W) : Prop where
  ok : f.Ok
  bank : d.cuts ⊆ f.bank
  out : ∀ h ∈ d.cuts, h ∉ d.inside h
  paired : ∀ h ∈ d.cuts, Paired f.mate (d.bag h)
  sub : ∀ h ∈ d.cuts, d.bag h ⊆ f.core d.cuts
  hit : ∀ h ∈ d.cuts, (d.reals f h).Nonempty
  nest : ∀ h ∈ d.cuts, ∀ k ∈ d.cuts, h ≠ k →
    d.bag h ⊆ d.inside k ∨ d.bag k ⊆ d.inside h ∨ Disjoint (d.bag h) (d.bag k)

namespace Lam

variable (l : Lam f d)
include l

theorem ne (hh : h ∈ d.cuts) : f.mate h ≠ h := l.ok.ne (l.bank hh)

theorem tip (hh : h ∈ d.cuts) : f.mate h ∈ d.inside h :=
  (Dual.mem_bag.mp ((l.paired h hh).mem (d.center h))).resolve_left (l.ne hh)

theorem not_real (hh : h ∈ d.cuts) : h ∉ f.real :=
  disjoint_left.mp (l.ok.aux_real l.bank) (f.aux_bud hh)

theorem nmem (hh : h ∈ d.cuts) (_hk : k ∈ d.cuts) (e : k ∈ d.inside h) :
    k ≠ h := fun eq => l.out h hh (eq ▸ e)

theorem pack (hh : h ∈ d.cuts) (hk : k ∈ d.cuts) (e : k ∈ d.inside h) :
    d.bag k ⊆ d.inside h := by
  have en := l.nmem hh hk e
  rcases l.nest k hk h hh en with h'|g|g
  · exact h'
  · exact False.elim (l.out k hk (g (d.under h e)))
  · exact False.elim (disjoint_left.mp g (d.center k) (d.under h e))

theorem strict (hh : h ∈ d.cuts) (hk : k ∈ d.cuts) (e : k ∈ d.inside h) :
    d.inside k ⊂ d.inside h :=
  ⟨(d.under k).trans (l.pack hh hk e), fun s => l.out k hk (s e)⟩

theorem smaller (hh : h ∈ d.cuts) (hk : k ∈ d.cuts) (e : k ∈ d.inside h) :
    (d.inside k).card < (d.inside h).card := card_lt_card (l.strict hh hk e)

theorem trans (hh : h ∈ d.cuts) (hk : k ∈ d.cuts) (e : k ∈ d.inside h)
    (g : x ∈ d.inside k) : x ∈ d.inside h := (l.strict hh hk e).1 g

theorem tip_iff (hh : h ∈ d.cuts) (hk : k ∈ d.cuts) :
    f.mate k ∈ d.inside h ↔ k = h ∨ k ∈ d.inside h := by
  constructor
  · intro he
    have hp := (l.paired h hh).mem (d.under h he)
    rwa [l.ok.inv, Dual.mem_bag] at hp
  · rintro (rfl|e)
    · exact l.tip hh
    · exact l.trans hh hk e (l.tip hk)

theorem paired_reals (hh : h ∈ d.cuts) : Paired f.mate (d.reals f h) := by
  have hn := l.not_real hh
  rw [show d.reals f h = f.real ∩ d.bag h by ext; grind]
  exact l.ok.paired.inter (l.paired h hh)

theorem real_part (hh : h ∈ d.cuts) {s : Finset V} (p : Paired f.mate s)
    (sub : s ⊆ f.real) : Paired f.mate (s ∩ d.inside h) := by
  have hn := l.not_real hh
  rw [show s ∩ d.inside h = s ∩ d.bag h by ext; grind]
  exact p.inter (l.paired h hh)

theorem disjoint (hh : h ∈ d.cuts) (hk : k ∈ d.cuts) (e : k ≠ h)
    (a : k ∉ d.inside h) (b : h ∉ d.inside k) : Disjoint (d.bag h) (d.bag k) :=
  (l.nest h hh k hk e.symm).resolve_left
    (fun hs => b (hs (d.center h))) |>.resolve_left (fun hs => a (hs (d.center k)))

theorem top_disjoint (sub : J ⊆ d.cuts) (hh : h ∈ d.top J) (hk : k ∈ d.top J)
    (e : h ≠ k) : Disjoint (d.bag h) (d.bag k) := by
  obtain ⟨hj,hn⟩ := Dual.mem_top.mp hh
  obtain ⟨kj,kn⟩ := Dual.mem_top.mp hk
  exact l.disjoint (sub hj) (sub kj) e.symm (kn h hj) (hn k kj)

theorem covered (sub : J ⊆ d.cuts) (hk : k ∈ J) :
    ∃ h ∈ d.top J, d.bag k ⊆ d.bag h := by
  let U := J.filter fun h => k ∈ d.bag h
  have hne : U.Nonempty := ⟨k, mem_filter.mpr ⟨hk, d.center k⟩⟩
  obtain ⟨h,hm,maxi⟩ := exists_max_image U (fun b => (d.inside b).card) hne
  obtain ⟨hj,he⟩ := mem_filter.mp hm
  refine ⟨h, Dual.mem_top.mpr ⟨hj, ?_⟩, ?_⟩
  · intro t ht e
    have ep := l.pack (sub ht) (sub hj) e
    have h' : t ∈ U := mem_filter.mpr ⟨ht,d.under t (ep he)⟩
    exact (l.smaller (sub ht) (sub hj) e).not_ge (maxi t h')
  · rcases Dual.mem_bag.mp he with rfl | he
    · exact Subset.refl _
    · exact (l.pack (sub hj) (sub hk) he).trans (d.under h)

theorem aux_inside (hh : h ∈ d.cuts) :
    f.aux d.cuts ∩ d.inside h = insert (f.mate h) (f.aux (d.below h)) := by
  ext i
  constructor
  · intro hi
    obtain ⟨ha,he⟩ := mem_inter.mp hi
    rw [l.ok.aux_iff] at ha
    rw [mem_insert,l.ok.aux_iff]
    rcases ha with hj|hj
    · exact Or.inr (Or.inl (Dual.mem_below.mpr ⟨hj,he⟩))
    · have hv := (l.paired h hh).mem (d.under h he)
      rw [Dual.mem_bag] at hv
      rcases hv with hv|hv
      · exact Or.inl (l.ok.exchange.mp hv)
      · exact Or.inr (Or.inr (Dual.mem_below.mpr ⟨hj,hv⟩))
  · intro hi
    rw [mem_insert,l.ok.aux_iff] at hi
    rcases hi with rfl | hj | hj
    · exact mem_inter.mpr ⟨f.aux_tip hh, l.tip hh⟩
    · obtain ⟨hc,hb⟩ := Dual.mem_below.mp hj
      exact mem_inter.mpr ⟨f.aux_bud hc,hb⟩
    · obtain ⟨hc,hb⟩ := Dual.mem_below.mp hj
      have eq := l.ok.inv i
      have hi := l.trans hh hc hb (l.tip hc)
      exact mem_inter.mpr ⟨l.ok.aux_iff.mpr (Or.inr hc),eq ▸ hi⟩

theorem aux_odd (hh : h ∈ d.cuts) : (f.aux d.cuts ∩ d.inside h).card % 2 = 1 := by
  have sub : d.below h ⊆ f.bank := (d.below_sub h).trans l.bank
  have hn : f.mate h ∉ f.aux (d.below h) := by
    rw [l.ok.tip (l.bank hh) sub, Dual.mem_below]
    exact fun e => l.out h hh e.2
  rw [l.aux_inside hh, card_insert_of_notMem hn, l.ok.aux_card sub]
  omega

theorem whole (hh : h ∈ d.cuts) :
    d.inside h = insert (f.mate h) (d.reals f h ∪ f.aux (d.below h)) := by
  have hs := (d.under h).trans (l.sub h hh)
  have e := l.aux_inside hh
  unfold Frame.core at hs
  ext i
  have := Finset.ext_iff.mp e i
  grind

theorem aux_first (sub : J ⊆ d.cuts) (ne : J.Nonempty) :
    ∃ b ∈ J, ∀ i ∈ f.aux J, i ∈ d.inside b → i = f.mate b := by
  obtain ⟨b,hb,hm⟩ := exists_min_image J (fun b => (d.inside b).card) ne
  refine ⟨b,hb,fun i hi he => ?_⟩
  have hn : ∀ k ∈ J, k ∉ d.inside b :=
    fun k hk e => (l.smaller (sub hb) (sub hk) e).not_ge (hm k hk)
  rcases l.ok.aux_iff.mp hi with hi|hi
  · exact False.elim (hn i hi he)
  · have hg := (l.paired b (sub hb)).mem (d.under b he)
    rw [Dual.mem_bag] at hg
    exact l.ok.exchange.mp (hg.resolve_right (hn _ hi))

end Lam

variable [Field K] {A : Mat V K} {L : Finset V}

structure Normal (f : Frame V) (d : Dual V W) (A : Mat V K) (L : Finset V) : Prop where
  edge : ∀ b ∈ d.cuts, Edge A b (f.mate b)
  tip : ∀ b ∈ d.cuts, ∀ x ∈ L, x ∉ d.inside b → x ≠ b → A (f.mate b) x = 0
  bud : ∀ b ∈ d.cuts, ∀ x ∈ d.inside b, x ≠ f.mate b → A b x = 0

variable [Fintype V]

theorem Normal.reg_aux (n : Normal f d A L) (l : Lam f d) (a : Alt A)
    (live : f.aux d.cuts ⊆ L) (sub : J ⊆ d.cuts) : Reg A (f.aux J) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases ne : J.Nonempty
    · obtain ⟨b,hb,one⟩ := l.aux_first sub ne
      have eb := a.flip (n.edge b (sub hb))
      have ex := f.aux_bud hb
      have ey := f.aux_tip hb
      have h : ∀ j ∈ f.aux J, Edge A (f.mate b) j → j = b := by
        intro j hj he
        by_contra hne
        have hj' : j ∉ d.inside b := fun e => a.ne he (one _ hj e).symm
        exact he (n.tip b (sub hb) j (live (f.aux_mono sub hj)) hj' hne)
      rw [reg_leaf a ey ex eb h, show f.aux J \ {f.mate b,b} = f.aux (J.erase b) by
        rw [← sdiff_singleton_eq_erase, l.ok.aux_sdiff (sub.trans l.bank)
          (singleton_subset_iff.mpr (l.bank (sub hb)))]
        simp only [Frame.aux, image_singleton]; ext; grind]
      exact ih _ (erase_ssubset hb) ((erase_subset ..).trans sub)
    · simp [not_nonempty_iff_eq_empty.mp ne]

end LDMI
