import GMP.Panels.Schedule.Archive

namespace GMP.Panels.Kernel

open GMP.Cost GMP.Reduction.ArrayCode GMP.Search GMP.Shell


def positions (x : Scope) := duplicate Position.blank x.1.2.2.positions

def codes (x : Scope) := duplicate ((0,0) : ℕ × ℕ) x.1.2.2.codes

def gates (x : Scope) := duplicate ((0,0,0) : Gate) x.1.2.2.gates

def flags (x : Scope) := duplicate false x.1.2.1

theorem positions_checked : Checked Bit (fun x => keep x (positions x)) :=
  duplicate_checked Position.blank (by certify_cost) (by certify_cost)

theorem codes_checked : Checked Bit (fun x => keep x (codes x)) :=
  duplicate_checked (0,0) (by certify_cost) (by certify_cost)

theorem gates_checked : Checked Bit (fun x => keep x (gates x)) :=
  duplicate_checked (0,0,0) (by certify_cost) (by certify_cost)

theorem flags_checked : Checked Bit (fun x => keep x (flags x)) :=
  duplicate_checked false (by certify_cost) (by certify_cost)

def library (x : Scope) : Run Trail.Library :=
  consume (two codes (two positions render)) Trail.prepare x

theorem library_checked : Checked Bit (fun x => keep x (library x)) :=
  consume_checked (two_checked codes_checked (two_checked positions_checked render_checked))
    Trail.prepare_checked

def bases (x : Scope) := two flags (two positions gates) x

theorem bases_checked : Checked Bit (fun x => keep x (bases x)) :=
  two_checked flags_checked (two_checked positions_checked gates_checked)

def directory (x : Scope) : Run Bundle :=
  let a := x.1.2.2
  GMP.Shell.setup a.positions a.scans a.palette.m x.1.1.1.1 x.2.2.1

theorem directory_checked : Checked Bit (fun x => keep x (directory x)) := by
  unfold directory
  apply GMP.Shell.checkedSetup <;> certify_cost

def records (x : Scope) :=
  consume directory (fun b => keep b (duplicate Meta.blank b.1.1)) x

theorem records_checked : Checked Bit (fun x => keep x (records x)) :=
  consume_checked directory_checked
    (duplicate_checked Meta.blank (by certify_cost) (by certify_cost))

end GMP.Panels.Kernel

