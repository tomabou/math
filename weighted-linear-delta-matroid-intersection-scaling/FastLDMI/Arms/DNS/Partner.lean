import FastLDMI.Arms.DNS.Attempt
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Physical pair partners, found once per heavy path -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}


structure Partners (h : V → V) (s : Finset V) (mate : V → V) : Prop where
  binary : Binary h
  link : ∀ i ∈ s, h (mate i) = h i
  other : ∀ i ∈ s, mate i ≠ i

namespace Partners
omit [DecidableEq V]

theorem mem (u : Partners h s mate) (w : Whole h s) (a : i ∈ s) : mate i ∈ s :=
  w _ a _ (u.link _ a)

theorem two (u : Partners h s mate) (a : i ∈ s) (q : h j = h i) :
    j = i ∨ j = mate i := u.binary.two (u.link _ a) (u.other _ a) q

theorem invol (u : Partners h s mate) (w : Whole h s) (a : i ∈ s) :
    mate (mate i) = i := by
  have p := u.mem w a
  exact ((u.two p (u.link _ a).symm).resolve_left (Ne.symm (u.other _ a))).symm

theorem restrict (u : Partners h s mate) (q : t ⊆ s) : Partners h t mate :=
  ⟨u.binary,fun _ p => u.link _ (q p),fun _ p => u.other _ (q p)⟩

end Partners

def seekPartner (h : V → V) (i : V) : List V → Measured V
  | [] => ⟨i,steps [.read,.jump,.read,.write]⟩
  | j :: l =>
    if h j = h i ∧ j ≠ i then
      ⟨j,steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.jump,.write]⟩
    else
      let r := seekPartner h i l
      ⟨r.result,r.time+steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,
        .read,.jump,.read,.jump,.write]⟩

theorem seekPartner_ok (p : j ∈ l) (q : h j = h i) (w : j ≠ i) :
    h (seekPartner h i l).result = h i ∧ (seekPartner h i l).result ≠ i := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [seekPartner]
    split
    next a => exact a
    next a => exact ih ((List.mem_cons.mp p).resolve_left (fun e => a (e ▸ And.intro q w)))

theorem seekPartner_time (h : V → V) (i : V) (l : List V) :
    (seekPartner h i l).time ≤ 4+15*l.length := by
  induction l with
  | nil => simp [seekPartner,steps]
  | cons x l ih =>
    rw [seekPartner]
    split <;> simp only [steps,List.length_cons,List.length_nil] <;> omega

def partners (h : V → V) (l : List V) :=
  scatter id (fun i => seekPartner h i l) l

theorem partners_ok (p : Binary h) (q : Whole h s) (a : l.toFinset = s) :
    Partners h s (partners h l).result := by
  have x (i) (v : i ∈ s) :
      h ((partners h l).result i) = h i ∧ (partners h l).result i ≠ i := by
    rw [partners,scatter_at _ _ (List.mem_toFinset.mp (a.symm ▸ v : i ∈ l.toFinset))]
    obtain ⟨j,u,w⟩ := p.mate i
    exact seekPartner_ok (List.mem_toFinset.mp (a.symm ▸ q i v j u)) u w
  exact ⟨p,fun i v => (x i v).1,fun i v => (x i v).2⟩

theorem partners_time (h : V → V) (l : List V) :
    (partners h l).time ≤ 3+(10+(4+15*l.length))*l.length :=
  scatter_time _ _ l (n := 4+15*l.length) (fun i _ => seekPartner_time h i l)

end FastLDMI.Arms.DNS
