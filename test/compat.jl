using Pkg
using SymbolicUtils
using Test

function with_isolated_symbolicutils(f)
    repo_dir = pkgdir(SymbolicUtils)
    prev_project = Base.active_project()
    return mktempdir() do dir
        try
            Pkg.activate(dir; io = devnull)
            Pkg.develop(Pkg.PackageSpec(path = repo_dir); io = devnull)
            f()
        finally
            if prev_project === nothing
                Pkg.activate(; io = devnull)
            else
                Pkg.activate(prev_project; io = devnull)
            end
        end
    end
end

@testset "Combinatorics compat excludes 1.0.3" begin
    comb_uuid = Base.UUID("861a8166-3701-5b0c-9a16-15d98fcdc6aa")
    withenv("JULIA_PKG_PRECOMPILE_AUTO" => "0") do
        for version in (v"1.0.2", v"1.1.0")
            with_isolated_symbolicutils() do
                Pkg.add(
                    Pkg.PackageSpec(
                        name = "Combinatorics", uuid = comb_uuid, version = version
                    );
                    io = devnull,
                )
                @test Pkg.dependencies()[comb_uuid].version == version
            end
        end

        with_isolated_symbolicutils() do
            @test_throws Pkg.Resolve.ResolverError Pkg.add(
                Pkg.PackageSpec(
                    name = "Combinatorics", uuid = comb_uuid, version = v"1.0.3"
                );
                io = devnull,
            )
        end
    end
end
