import WLMI.Flow.FlowPress

/-! # Batch transformation. Rows, annotations, stopping points and cost are tied
to the same pulls. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

namespace Batch
variable (site : Site K U V ε) (cmd : Pull K X (Tok V)) (h b d : ℕ)

variable {b}
variable (M : Press K U V Q b ρ) (i : V) (ci : Build K (fun _ : U => i) 10)
    {row : V → Q} {R E : ℕ}

def overhead (ε : ℕ) := cheap ε + 1000

theorem drain (r : List (Note V Q)) (v : U) (x : X) :
    let f := (stepCode site cmd h d M i ci).program.run
    Segment f (v,x,r) r (v,x,[]) ∧ spent f (v,x,r) r.length ≤ 200*r.length := by
  dsimp only
  induction r with
  | nil => exact ⟨.nil _,by simp [spent]⟩
  | cons e r ih =>
    obtain ⟨a,t⟩ := (stepCode site cmd h d M i ci).spec (v,x,e::r)
    have k : ((stepCode site cmd h d M i ci).program.run (v,x,e::r)).1 = (e,v,x,r) := by
      apply a.trans; simp [advance,unload,pop]; try rfl
    refine ⟨.cons k ih.1,?_⟩
    rw [length_cons,spent,k]
    have hk : ((stepCode site cmd h d M i ci).program.run (v,x,e::r)).2 ≤ 200 :=
      t.trans (by simp [pay,pop])
    dsimp only; have := ih.2; omega

variable {M h d site}
theorem process (hs : site.At seed H) (m : Ready M seed row)
    (w : Bits N l) (hb : 0 < b) (p : List (Tok V))
    (k : Clip H h b 0 p) (hp : p.length ≤ d) (x x' : X) (a : Segment cmd.run x p x') :
    let f := (stepCode site cmd h d M i ci).program.run
    Segment f (seed w,x,[]) (p.map (note H row)) (seed w,x',[]) ∧
      spent f (seed w,x,[]) p.length ≤ spent cmd.run x p.length +
        (query ρ*b+overhead ε*p.length) := by
  cases p with
  | nil => exact (k.nonempty rfl).elim
  | cons e p =>
    dsimp only
    have hw : vol H (e::p) ≤ b := by simpa using k.capacity.1
    obtain ⟨j,r⟩ := drain site cmd h d M i ci (p.map (note H row)) (seed w) x'
    obtain ⟨gr,gt⟩ := gather_ok cmd hs w k hp a
    have u : collect site cmd h b d (seed w,x) =
        (seed w,x',vol H (e::p),((e::p).map (tagIt H)).reverse,(items H (e::p)).reverse) := by
      rw [collect,gr]; rfl
    obtain ⟨c,t⟩ := (stepCode site cmd h d M i ci).spec (seed w,x,[])
    have y : ((stepCode site cmd h d M i ci).program.run (seed w,x,[])).1 =
        (note H row e,seed w,x',p.map (note H row)) := by
      apply c.trans
      simp only [advance,pop,ite_true,u,fry_ok i m w hw]; rfl
    refine ⟨.cons y j,?_⟩
    rw [length_cons,spent,y]
    simp only [length_map] at r
    apply (Nat.add_le_add t r).trans
    simp only [pay,pop,ite_true,u,waitCost,length_reverse,length_map,length_cons]
    simp only [length_cons] at gt
    unfold query overhead
    rw [Nat.mul_comm b ρ]
    ring_nf at gt ⊢
    omega

theorem done (hs : site.At seed H) (m : Ready M seed row)
    (w : Bits N l) (hb : 0 < b) (hc : Capped h p) (hp : p.length ≤ d)
    (hr : query ρ ≤ R) (he : overhead ε ≤ E) (x : X) (a : Plays cmd.run x p) :
    let r := reader site cmd h d M i ci
    Plays r.pull.run (r.boot (seed w,x)) (p.map (note H row)) ∧
    Charged H h b R E p (spent cmd.run x) (spent r.pull.run (r.boot (seed w,x))) := by
  apply charge hb (fun x => (seed w,x,[])) _ _ (.inr hc) hp a
  intro q k l y z f
  obtain ⟨c,r⟩ := process cmd i ci hs m w hb q k l y z f
  exact ⟨c,r.trans (by gcongr)⟩

end Batch
end WLMI.Flow
end

/-! # A binary pipeline of single-token readers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

def setup (ε h : ℕ) := (cheap ε + 100) * stages h

structure Line (K U V : Type) [Field K] [DecidableEq K] (ε h : ℕ) where
  run : ∀ {X : Type}, Pull K X (Tok V) → Reader K U X (Tok V) (setup ε h)

def Sound (m : Line K U V ε h) (seed : Bits N l → U) (G : V → List V) (S : Finset V)
    (b ρ δ d : ℕ) :=
  ∀ {X : Type} (f : Pull K X (Tok V)),
    Covered f (m.run f) seed G S h b (query ρ) (Batch.overhead ε) δ d

def single (o : Port K U P V V ε ρ) : Line K U V ε 0 :=
  ⟨fun f => (Leaf.reader o f).cap (by rw [setup,show stages 0 = 1 from rfl,mul_one]; omega)⟩

theorem single_ok {o : Port K U P V V ε ρ} (ho : Tracked o seed S S G id δ) :
    Sound (single o) seed G S b ρ δ d := by
  intro X f
  exact Leaf.covered f ho le_rfl (by unfold Batch.overhead; omega)

theorem setup_join (ε h : ℕ) :
    setup ε h + cheap ε + 5 + cheap ε + 5 + cheap ε + 5 + setup ε h + 5 ≤ setup ε (h+1) := by
  rw [setup,setup,stages_succ,Nat.mul_add,Nat.mul_add]; omega

variable (up down : Line K U V ε h) (site : Site K U V ε)
  (o : Port K U P V Q ε ρ) (M : Batch.Press K U V Q (2*b) ρ)
  (ci : Build K (fun _ : U => i) 10) (d : ℕ)

def bridge (cmd : Pull K X (Tok V)) : Reader K U X (Tok V) (setup ε (h+1)) := by
  let a := up.run cmd
  let c := Batch.reader o.site a.pull (h+1) d M i ci
  let f := Emit.reader o c.pull
  let g := Gate.reader site f.pull i ci h (2*b)
  let j := down.run g.pull
  exact (a.add (c.add (f.add (g.add j)))).cap (by have := setup_join ε h; omega)

def line : Line K U V ε (h+1) := ⟨bridge up down site o M ci d⟩

variable {up down site o M d}

theorem errors {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k) (δ h : ℕ) :
    (m+1)*δ*stages h + n*δ + (k+1)*δ*stages h ≤ (k+1)*δ*stages (h+1) := by
  have f : (m+1)*δ*stages h ≤ (k+1)*δ*stages h := by gcongr
  have g : n * δ ≤ (k+1) * δ := Nat.mul_le_mul_right _ (by omega)
  rw [stages_succ,Nat.mul_add,Nat.mul_add]
  omega

theorem line_ok {row : V → Q}
    (cf : Divide G H L) (hb : 0 < b)
    (hi : Sound up seed G H b ρ δ d)
    (lo : Sound down seed G L b ρ δ d)
    (hk : site.At seed (H∪L)) (ho : Tracked o seed L H G row δ)
    (hm : Batch.Ready M seed row) :
    Sound (line up down site o M ci d) seed G (H∪L) (2*b) ρ δ d := by
  intro X cmd p hp hr hc
  let a := up.run cmd
  let c := Batch.reader o.site a.pull (h+1) d M i ci
  let f := Emit.reader o c.pull
  let g := Gate.reader site f.pull i ci h (2*b)
  let j := down.run g.pull
  obtain ⟨q,hq,hq'⟩ := hi cmd p (hp.sub subset_union_left)
    (hr.low (Nat.le_succ _)) (hc.low (Nat.le_succ _))
  obtain ⟨u,hu⟩ := issue G H L L q
  have xg := hu.shape (h+1)
  have pos : 0 < 2*b := by omega
  obtain ⟨w,hw⟩ := Gated.exists i (H∪L) h pos 0 (Nat.zero_le _) u
  have rl : Raw L w :=
    (hu.seeds ((hp.sub subset_union_right).byView (hq.away _ cf.apart.symm))).byView (hw.real L)
  have cq := hq.last _ (Nat.le_succ _) hc
  have cu := xg.last _ le_rfl cq
  obtain ⟨z,hz,hz'⟩ := lo g.pull w rl hw.ready ((hw.end_higher le_rfl cu).low (Nat.le_succ _))
  refine ⟨z,join cf pos hp hq xg hw hz,fun lz => ?_⟩
  have lu := hw.puff.length.trans hz.puff.length
  have lq := xg.puff.length.trans lu
  have ce : cheap ε ≤ Batch.overhead ε := Nat.le_add_right ..
  have pe := Emit.emits c.pull ho hu (h+1) le_rfl ce
  have ph := hq' (lq.trans lz)
  have pl := hz' lz
  refine (((ph.and pe).and pl).map ?_).loosen (errors lq lu _ _)
  rintro w' ⟨⟨ha,hf⟩,hj⟩ x hx
  obtain ⟨aq,bq⟩ := ha x hx
  let y := a.boot (seed w',x)
  obtain ⟨ac,bc⟩ := Batch.done a.pull i ci ho.1 hm w' pos cq (lq.trans lz) le_rfl le_rfl y aq
  let v := c.boot (seed w',y)
  obtain ⟨af,bf⟩ := hf v ac
  let s := f.boot (seed w',v)
  obtain ⟨ag,bg⟩ := (Gate.works f.pull ci hk w' hw s af).grow le_rfl ce
  obtain ⟨aj,bj⟩ := hj (g.boot (seed w',s)) ag
  exact ⟨aj,bill_branch hb cf.apart hr hq.puff xg.puff hw hz.puff bq bc bf bg bj⟩

end WLMI.Flow
end

/-! # Stopping at the first successful entry -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

def win (W : Finset V) (e : Tok V) := e.1 = 1 ∧ e.2 ∈ W
def done (W : Finset V) (h : ℕ) (e : Tok V) := win W e ∨ 5+h ≤ e.1
variable {W : Finset V}

inductive Cut (a : Tok V → Prop) : List (Tok V) → List (Tok V) → Prop
  | nil : Cut a [] []
  | last {e : Tok V} {p : List (Tok V)} (g : a e) : Cut a (e::p) [e]
  | more {e : Tok V} {p q : List (Tok V)} (g : ¬a e) (k : Cut a p q) :
      Cut a (e::p) (e::q)

theorem cut (c : Capped h p) (W : Finset V) : ∃ q, Cut (done W h) p q := by
  classical
  induction c with
  | last g => exact ⟨_,.last (.inr g)⟩
  | @more p e _ ih =>
    by_cases he : done W h e
    · exact ⟨_,.last he⟩
    · obtain ⟨_,k⟩ := ih
      exact ⟨_,.more he k⟩

theorem Cut.pre {a : Tok V → Prop} (k : Cut a p q) : q <+: p := by
  induction k with
  | nil => exact nil_prefix
  | last => exact cons_prefix_cons.mpr ⟨rfl,nil_prefix⟩
  | more _ _ ih => exact cons_prefix_cons.mpr ⟨rfl,ih⟩

theorem Capped.count (g : Capped h p) : 1 ≤ bar h p := by
  induction g with
  | last he => rw [bar_cons,ite_eq_left he,bar_nil]
  | more _ ih => rw [bar_cons]; omega

theorem Cut.points (g : Capped h p) (c : bar h p ≤ 1) (a : Cut (done W h) p q) :
    Cut (win W) (visible p) (visible q) := by
  induction a with
  | nil => cases g
  | @last e p w =>
    rcases w with h₁|h₁
    · simp only [visible_cons,ite_eq_left (show e.1 < 3 by have := h₁.1; omega),visible_nil]
      exact .last h₁
    · rw [bar_cons,ite_eq_left h₁] at c
      rcases g.head with ⟨rfl,_⟩|g
      · simp [visible_cons,show ¬e.1 < 3 by omega]; exact .nil
      · have := g.count; omega
  | @more e p q w a ih =>
    rcases g.head with ⟨_,h⟩|g
    · exact (w (.inr h)).elim
    rw [bar_cons] at c
    have k := ih g (by omega)
    rw [visible_cons,visible_cons]; split
    · exact .more (fun v => w (.inl v)) k
    · exact k

variable [Fintype V]

def Sources (G : V → List V) (W : Finset V) (r : List V) (p : List (Tok V)) :=
  ∃ q A, Run G univ univ (r.map ask) q A ∧ Cut (win W) q p

def began (h : ℕ) (i : V) (r : List V) := r.map ask ++ [mark h i]

variable {r : List V}

theorem begin_ok (h : ℕ) (i : V) (r : List V) :
    Raw univ (began h i r) ∧ HeightOK h (began h i r) ∧ Capped h (began h i r) ∧
    bar h (began h i r) = 1 ∧ visible (began h i r) = r.map ask := by
  induction r with
  | nil =>
    have h₁ : 5+h ≤ (mark h i).1 := by rw [mark_tag]
    simp only [began,List.map_nil,List.nil_append]
    refine ⟨?_,?_,.last h₁,?_,?_⟩
    · intro e he; obtain rfl := List.mem_singleton.mp he
      exact fun a => (mark_inactive _ _ _ a).elim
    · intro e he; obtain rfl := List.mem_singleton.mp he
      exact .inr h₁
    · rw [bar_cons,bar_nil,ite_eq_left h₁]
    · rw [visible_cons,ite_eq_right (by omega),visible_nil]
  | cons j r ih =>
    obtain ⟨a,b,c,d,f⟩ := ih
    rw [show began h i (j::r) = ask j::began h i r by rfl]
    refine ⟨?_,?_,.more c,?_,?_⟩
    · intro e he; rcases List.mem_cons.mp he with rfl|k
      · exact fun _ => rfl
      · exact a _ k
    · intro e he; rcases List.mem_cons.mp he with rfl|k
      · exact .inl (by simp [ask])
      · exact b _ k
    · rw [bar_cons,d,ite_eq_right (by simp [ask]),zero_add]
    · rw [visible_cons,f,ite_eq_left (by simp [ask])]; rfl

theorem began_vol (hr : r.Nodup) (T : Finset V) : vol T (began h i r) ≤ T.card := by
  have hv : took T (began h i r) = (r.filter (· ∈ T)).map ask := by
    induction r with
    | nil => simp [began,took_cons,mark_inactive]
    | cons j r ih =>
      rw [show began h i (j::r) = ask j::began h i r from rfl,took_cons,ih hr.of_cons]
      simp only [List.filter_cons,localAt,ask,show 0 < 4 by decide,true_and,decide_eq_true_eq]
      split <;> rfl
  unfold vol
  rw [hv,length_map,← List.toFinset_card_of_nodup (hr.filter _)]
  exact Finset.card_le_card (fun x hx => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)

end WLMI.Flow
end

/-! # Bounding the amount of speculative work by the useful output -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

variable [Fintype V] {r : List V}

theorem Witness.capture {v : Tok V} (a : Witness univ p) (k : q <+: p)
    (g : v ∈ q) (f : v.1 < 4) : enter v.2 ∈ visible q := by
  have ht : v ∈ took {v.2} q :=
    List.mem_filter.mpr ⟨g,decide_eq_true ⟨f,Finset.mem_singleton_self _⟩⟩
  have hp : took {v.2} q <+: took {v.2} p := k.filter _
  have h₁ : enter v.2 ∈ took {v.2} q := by
    obtain ⟨u,hu⟩ := hp
    have w := a v.2 (mem_univ _)
    rw [← hu] at w
    generalize took {v.2} q = s at ht w ⊢
    cases s with
    | nil => contradiction
    | cons e s =>
      simp only [cons_append,cons_ne_nil,List.head?_cons,Option.some.injEq,false_or] at w
      exact List.mem_cons.mpr (.inl w.symm)
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp h₁).1,by simp [enter]⟩

theorem Shape.volume (a : Shape G univ h (began h i r) p) (hr : r.Nodup) (k : q <+: p) :
    vol univ q ≤ (h+3)*(visible q).length := by
  let T := ((visible q).map Prod.snd).toFinset
  have ht : T.card ≤ (visible q).length := by
    simpa using (List.toFinset_card_le (l := (visible q).map Prod.snd))
  have same : took univ q = took T q := by
    apply List.filter_congr
    intro e he
    have hm : e.1 < 4 → e.2 ∈ T := by
      intro hp
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨enter e.2,a.seen.capture k he hp,rfl⟩)
    by_cases t : e.1 < 4
    · simp [localAt,t,hm t]
    · simp [localAt,t]
  have hv : vol univ q = vol T q := congrArg List.length same
  rw [hv]
  have m := a.size T
  rw [univ_inter] at m
  calc
    _ ≤ vol T p := vol_pre T k
    _ ≤ _ := m
    _ ≤ T.card + (h+2)*T.card := Nat.add_le_add_right (began_vol hr T) _
    _ = (h+3)*T.card := by ring
    _ ≤ _ := by gcongr

def limit (m h : ℕ) := (h+4)^2*(m+1)

theorem Shape.total (a : Shape G univ h (began h i r) p) (hr : r.Nodup) :
    p.length ≤ limit (Fintype.card V) h := by
  have k : vol univ p ≤ Fintype.card V + (h+2)*Fintype.card V := by
    have g := a.size univ
    have u := began_vol (h:=h) (i:=i) hr univ
    simp only [univ_inter,card_univ] at g u; omega
  have s := a.len
  have r₀ : r.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hr]
    exact Finset.card_le_univ _
  simp only [began,length_append,length_map,length_singleton,card_univ] at s
  apply s.trans
  have u := Nat.mul_le_mul_left h k
  unfold limit
  ring_nf at u ⊢
  omega

theorem Shape.one (a : Shape G univ h (began h i r) p) (k : q <+: p) :
    bar h q ≤ 1 := by
  obtain ⟨x,hx,v,_⟩ := a.puff.cut q k
  rw [← v h le_rfl,← (begin_ok h i r).2.2.2.1]
  exact bar_pre h hx

theorem Shape.bound (a : Shape G univ h (began h i r) p) (hr : r.Nodup) (k : q <+: p) (b : ℕ) :
    weight h b (vol univ q) (bar h q) ≤ 100*(h+1)^3*((visible q).length+b) := by
  apply le_trans (b:=weight h b ((h+3)*(visible q).length) 1)
  · have := a.one k
    have := a.volume hr k
    unfold weight
    gcongr
  · unfold weight; ring_nf; omega

end WLMI.Flow
end
