import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Reporter
import Rank2.Large.Bridge

/-! A row is scattered into the ambient coordinates after a local
product. Both compact indices and the two-row block are formed once. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace Rank2.Online.Batch
open Large Listing
variable {m c n w H D : ℕ} {A G : Finset (Fin m)} {I J : Type}
    [Fintype I] [Address I] [Fintype J] [Address J] {u : Scheme n w H D}

@[macro_inline] def Atlas.extend (t : Atlas G) (hc : limit m+12 ≤ c := by decide) :
    EC (Row.extend t.logical) c 8 := by
  let v := (t.writeBack (c:=c-3) (by omega)).mono (show c-3+3 ≤ c by omega) le_rfl
  rw [Row.extend]
  refine EC.seq (c:=c) (b:=2) (EC.pair (c:=c) (EC.tab (I:=Line m) (a:=0) (fun _ => EC.lit false (by omega)) (by change 0+3+1 ≤ c;omega))
    (EC.atIdx EC.arg () (by omega))) ?_
  exact EC.tab (fun _ => v) (by change 5+1+1 ≤ c;omega)

@[macro_inline] def Atlas.pickRows (s : Atlas A) (t : Atlas G)
    (B : Finset (Line m)) (h : coords A ⊆ B)
    (hc : limit m+12 ≤ c := by decide) :
    EC (Code.getRows (Site.orderedRow s.logical h) (id : Line G.card → Line G.card)) c 4 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  letI := keyed s.count s.exact_size
  letI := keyedList s.count s.exact_size
  have hfee : fee (Line G.card)=3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  have hfee' : fee (Line A.card)=3 := by
    change @Listing.fee _ _ (keyedList s.count s.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  have hm : Fintype.card (Fin A.card) ≤ m := by simpa using A.card_le_univ
  have ht := limit_mono hm
  refine EC.mono (a:=fee (Line A.card)+1) ?_ le_rfl (by omega)
  refine EC.tab (a:=fee (Line G.card)+1) (fun i => EC.tab (a:=limit (Fintype.card (Fin A.card))+0+1)
    (fun j => ?_) (by omega)) (by omega)
  let a : A → B := fun z => ⟨(z.val,i.2),h ((in_coords ..).mpr z.property)⟩
  exact EC.pull (c:=c) (a:=0) (p:=fun z : A => Code.get .arg (a z) j)
    (v:=id) s.location i.1 (fun z => by emit_ec)

noncomputable def bridgePart (u : Scheme n w H D) (α : Site m I J)
    (s : CompactIndex.Book A) (t : CompactIndex.Book G)
    (B : Finset (Line m)) (h : coords A ⊆ B) :
    Code α.Frame (Mat (Line A.card) (Line G.card)) :=
  (u.action α.Y α.Z B α.W α.left α.base α.rows α.moved α.pivot
    (α.base.seq (Code.getRows ((↑) : B → Line m) t.outer))
    (α.base.seq (Code.getRows ((↑) : α.W → Line m) t.outer))
    (α.left.seq (Code.getRows ((↑) : α.Y → I) t.outer))).seq
      (Code.getRows (Site.orderedRow s h) id)

theorem bridgePart_eq (u : Scheme n w H D) (α : Site m I J)
    (s : CompactIndex.Book A) (t : CompactIndex.Book G)
    (B : Finset (Line m)) (h : B=coords A) :
    Site.bridgeCode u α s t = bridgePart u α s t B h.ge := by subst B;rfl

@[macro_inline] def SchemeEC.bridgeAt (f : SchemeEC u) (α : Site m I J)
    (s : Atlas A) (t : Atlas G) (B : Finset (Line m)) (h : coords A ⊆ B)
    (hc : limit m+20 ≤ c := by decide) :
    EC (bridgePart u α s.logical t.logical B h) c 140 := by
  let l : EC α.left c 1 := EC.fst
  let r : EC α.rows c 5 := by emit_ec
  let y : EC α.base c 3 := by emit_ec
  let x : EC α.moved c 7 := by emit_ec
  let q : EC α.pivot c 7 := by emit_ec
  let b := y.seq (t.slice ((↑) : B → Line m) (by change limit m+1+10 ≤ c;omega))
  let w := y.seq (t.slice ((↑) : α.W → Line m) (by change limit m+1+10 ≤ c;omega))
  let v := l.seq (t.slice ((↑) : α.Y → I) (by change limit m+1+10 ≤ c;omega))
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : fee (Line G.card)=3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  rw [bridgePart,← keyed_eq t.count t.exact_size]
  exact ((f.action l y r x q b w v (by omega)).seq (s.pickRows t B h (by omega))).mono
    le_rfl (by simp only [Auto.feeSet];omega)

theorem bridge_price (u : Scheme n w H D) (α : Site m I J)
    (s : CompactIndex.Book A) (t : CompactIndex.Book G) :
    AtLeast (Site.bridgeCode u α s t) (coords A).card := by
  rw [Site.bridgeCode,coords_size,← line_card]
  refine AtLeast.weaken (AtLeast.seq (AtLeast.none _) (AtLeast.tab _)) (by omega)

@[macro_inline] def SchemeEC.bridgeRaw (f : SchemeEC u) (α : Site m I J)
    (s : Atlas A) (t : Atlas G) (hc : limit m+21 ≤ c := by decide) :
    EC (Site.bridgeCode u α s.logical t.logical) c 142 := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.prepareEq (fun _ => rows A) (rows_eq A)
    ((Nat.le_add_right _ 32).trans (rows_work A)) (rows_peak A) ?_
    (bridge_price _ _ _ _)
  intro B hB
  rw [bridgePart_eq u α _ _ B hB]
  exact f.bridgeAt α s t B hB.ge (by omega)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def SchemeEC.bridgeExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (α : Site m I J)
    (s : Atlas A) (t : Atlas G) (hc : limit m+21 ≤ c)
    (height : K → ℕ) (data : Storage (α.Frame) K) :=
  (SchemeEC.bridgeRaw f α s t hc).run height data

@[noinline, nospecialize] def SchemeEC.bridgeJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (α : Site m I J)
    (s : Atlas A) (t : Atlas G) (hc : limit m+21 ≤ c) :
    EC (Site.bridgeCode guarded.spec.scheme α s.logical t.logical) c 142 :=
  { run := fun height data => SchemeEC.bridgeExec guarded f α s t hc height data
    ok := (SchemeEC.bridgeRaw f α s t hc).ok
    same := (SchemeEC.bridgeRaw f α s t hc).same }

@[macro_inline] def SchemeEC.bridge (f : SchemeEC u) (α : Site m I J)
    (s : Atlas A) (t : Atlas G) (hc : limit m+21 ≤ c := by decide) :
    EC (Site.bridgeCode u α s.logical t.logical) c 142 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Site.bridgeCode g.scheme α s.logical t.logical) c 142)
    (fun g f => SchemeEC.bridgeJob g f α s t hc)
    (Kernel.mk u) f

@[macro_inline] def SchemeEC.carryAt (f : SchemeEC u) (α : Site m I J)
    (s : Atlas A) (t : Atlas G) (hc : limit m+21 ≤ c := by decide) :
    EC (Site.carryAt u α s.logical t.logical) c 156 := by
  let e := EC.seq (EC.fst (B:=Reporter.LineRow A.card)) (f.bridge (c:=c) α s t hc)
  let r := t.extend (c:=c) (by omega)
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  letI := keyed s.count s.exact_size
  letI := keyedList s.count s.exact_size
  have hfee : fee (Line G.card)=3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  have hfee' : fee (Line A.card)=3 := by
    change @Listing.fee _ _ (keyedList s.count s.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  rw [Site.carryAt,← keyed_eq t.count t.exact_size,← keyed_eq s.count s.exact_size]
  exact (f.times EC.snd e (by change 8+1+_+_ ≤ _;omega)).seq r

@[macro_inline] def SchemeEC.carry (f : SchemeEC u) (α : Site m I J)
    (A G : Finset (Fin m)) (hc : limit m+24 ≤ c := by decide) :
    EC (Site.carry u α A G) c 198 := by
  let s := (atlas (A:=α.Carry A) (c:=c-6) A (by omega)).mono (show c-6+6 ≤ c by omega) le_rfl
  let t := (atlas (A:=α.Carry A) (c:=c-6) G (by omega)).mono (show c-6+6 ≤ c by omega) le_rfl
  rw [Site.carry]
  refine EF'.route (b:=177) s (fun v => ?_)
  exact EF'.route t (fun w => f.carryAt α v w (by omega))

end Rank2.Online.Batch
