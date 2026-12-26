#!/usr/bin/env ruby
# frozen_string_literal: true

# The Ruby gem and the Rust crates are released with the same version number
# (CHANGELOG.md is the changelog of both), so a version that is not the same
# in all the places it is written is a mistake:
#
#   ruby/lib/natsuzora/version.rb         Natsuzora::VERSION
#   rust/Cargo.toml                       [workspace.package] version, and the
#                                         versions asked for natsuzora-core and
#                                         natsuzora in [workspace.dependencies]
#                                         (natsuzora-core exactly, "=X.Y.Z": it
#                                         is released with natsuzora, for it only)
#   CHANGELOG.md, ruby/CHANGELOG.md       a section "## X.Y.Z" for the release
#
# A pre-release is written the way each side takes it: 0.7.0-rc.1 in Cargo.toml,
# 0.7.0.rc.1 for the gem (RubyGems reads 0.7.0-rc.1 as 0.7.0.pre.rc.1).
#
#   ruby .github/scripts/check_versions.rb            # the files agree
#   ruby .github/scripts/check_versions.rb TAG        # and the tag (v0.7.0,
#                                                     # rust-v0.7.0-rc.1, ...) too

ROOT = File.expand_path('../..', __dir__)

def read(path)
  File.read(File.join(ROOT, path))
end

def same(version)
  version.tr('-', '.')
end

gem_version = read('ruby/lib/natsuzora/version.rb')[/VERSION = '([^']+)'/, 1]
cargo = read('rust/Cargo.toml')
rust_version = cargo[/^\[workspace\.package\]\n(?:.*\n)*?version = "([^"]+)"/, 1]

errors = []
errors << 'no version in ruby/lib/natsuzora/version.rb' unless gem_version
errors << 'no version in rust/Cargo.toml' unless rust_version

if gem_version && rust_version
  begin
    Gem::Version.new(gem_version)
  rescue ArgumentError
    errors << "the gem version #{gem_version} is not a RubyGems version"
  end
  if same(gem_version) != same(rust_version)
    errors << "the gem is #{gem_version} and the Rust crates are #{rust_version}"
  end

  { 'natsuzora-core' => "=#{rust_version}", 'natsuzora' => rust_version }.each do |name, wanted|
    asked = cargo[/^#{name} = \{[^}]*version = "([^"]+)"/, 1]
    errors << "[workspace.dependencies] asks for #{name} #{asked.inspect}, not #{wanted.inspect}" if asked != wanted
  end

  release = rust_version.split('-').first
  %w[CHANGELOG.md ruby/CHANGELOG.md].each do |file|
    errors << "no \"## #{release}\" in #{file}" unless read(file).match?(/^## #{Regexp.escape(release)}$/)
  end

  if (tag = ARGV.first)
    from_tag = tag.sub(/\A(?:rust-)?v/, '')
    errors << "the tag #{tag} is not #{rust_version}" if same(from_tag) != same(rust_version)
  end
end

puts "gem: #{gem_version.inspect}  rust: #{rust_version.inspect}#{"  tag: #{ARGV.first}" if ARGV.first}"
errors.each { |e| warn "error: #{e}" }
exit(errors.empty? ? 0 : 1)
