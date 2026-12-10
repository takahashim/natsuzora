import Lake
open Lake DSL

package natsuzora_formal

lean_lib Natsuzora

@[default_target]
lean_exe worker where
  root := `Worker.Main

lean_exe enum where
  root := `Enum.Main
